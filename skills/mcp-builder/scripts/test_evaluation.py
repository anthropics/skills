"""Tests for the parallel tool_use handling in evaluation.py (#2201).

agent_loop talks to the Anthropic API and an MCP server; both are faked here
so the tests run offline with no API key and no server.
"""

import asyncio
import sys
import types
from pathlib import Path
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))

# Stub the third-party imports before importing evaluation.
_anthropic_stub = types.ModuleType("anthropic")
_anthropic_stub.Anthropic = object
sys.modules.setdefault("anthropic", _anthropic_stub)
_connections_stub = types.ModuleType("connections")
_connections_stub.create_connection = lambda **kwargs: None
sys.modules.setdefault("connections", _connections_stub)

import evaluation  # noqa: E402


def _tool_use_block(block_id, name, tool_input=None):
    return SimpleNamespace(type="tool_use", id=block_id, name=name, input=tool_input or {})


def _text_block(text):
    return SimpleNamespace(type="text", text=text)


def _response(stop_reason, content):
    return SimpleNamespace(stop_reason=stop_reason, content=content)


class FakeMessages:
    """Stands in for client.messages; serves queued responses, records calls."""

    def __init__(self, responses):
        self._responses = list(responses)
        self.calls = []

    def create(self, **kwargs):
        # Snapshot the message list: agent_loop keeps appending to the same
        # list after the call, so the recorded call must hold a copy.
        self.calls.append({**kwargs, "messages": list(kwargs["messages"])})
        return self._responses.pop(0)


class FakeClient:
    def __init__(self, responses):
        self.messages = FakeMessages(responses)


class FakeConnection:
    """Stands in for an MCP connection; records calls, returns canned results."""

    def __init__(self, results=None, failing=None):
        self.results = results or {}
        self.failing = set(failing or [])
        self.calls = []

    async def call_tool(self, name, tool_input):
        self.calls.append((name, tool_input))
        if name in self.failing:
            raise RuntimeError(f"boom from {name}")
        return self.results.get(name, f"result-of-{name}")


def _run_agent_loop(client, connection):
    return asyncio.run(
        evaluation.agent_loop(client, "test-model", "What time is it?", [], connection)
    )


def test_all_tool_use_blocks_in_a_turn_are_answered():
    # Arrange: one turn with two tool_use blocks, then a final answer.
    first = _response("tool_use", [
        _tool_use_block("toolu_1", "get_time"),
        _tool_use_block("toolu_2", "get_date"),
    ])
    final = _response("end_turn", [_text_block("<response>done</response>")])
    client = FakeClient([first, final])
    connection = FakeConnection({"get_time": "10:00", "get_date": "2026-12-03"})

    # Act
    text, metrics = _run_agent_loop(client, connection)

    # Assert: both tools ran, in order.
    assert connection.calls == [("get_time", {}), ("get_date", {})]
    assert metrics["get_time"]["count"] == 1
    assert metrics["get_date"]["count"] == 1
    assert text == "<response>done</response>"

    # The second messages.create call must carry ONE user message holding a
    # tool_result for EVERY tool_use block of the previous turn; otherwise
    # the API rejects the call with a 400.
    second_call_messages = client.messages.calls[1]["messages"]
    user_messages = [m for m in second_call_messages if m["role"] == "user"]
    assert len(user_messages) == 2  # the question + the tool results
    tool_results = user_messages[1]["content"]
    assert [r["tool_use_id"] for r in tool_results] == ["toolu_1", "toolu_2"]
    assert [r["content"] for r in tool_results] == ["10:00", "2026-12-03"]


def test_single_tool_use_block_still_works():
    first = _response("tool_use", [_tool_use_block("toolu_1", "get_time")])
    final = _response("end_turn", [_text_block("<response>done</response>")])
    client = FakeClient([first, final])
    connection = FakeConnection({"get_time": "10:00"})

    text, metrics = _run_agent_loop(client, connection)

    assert connection.calls == [("get_time", {})]
    assert metrics["get_time"]["count"] == 1
    assert text == "<response>done</response>"
    tool_results = client.messages.calls[1]["messages"][-1]["content"]
    assert [r["tool_use_id"] for r in tool_results] == ["toolu_1"]


def test_failing_tool_does_not_block_other_tool_use_blocks():
    first = _response("tool_use", [
        _tool_use_block("toolu_1", "broken_tool"),
        _tool_use_block("toolu_2", "get_time"),
    ])
    final = _response("end_turn", [_text_block("<response>done</response>")])
    client = FakeClient([first, final])
    connection = FakeConnection({"get_time": "10:00"}, failing={"broken_tool"})

    text, _ = _run_agent_loop(client, connection)

    assert connection.calls == [("broken_tool", {}), ("get_time", {})]
    tool_results = client.messages.calls[1]["messages"][-1]["content"]
    assert len(tool_results) == 2
    assert "Error executing tool broken_tool" in tool_results[0]["content"]
    assert tool_results[1]["content"] == "10:00"
    assert text == "<response>done</response>"


def test_dict_tool_results_are_json_encoded():
    first = _response("tool_use", [
        _tool_use_block("toolu_1", "lookup"),
        _tool_use_block("toolu_2", "lookup"),
    ])
    final = _response("end_turn", [_text_block("<response>done</response>")])
    client = FakeClient([first, final])
    connection = FakeConnection({"lookup": {"a": 1}})

    _, metrics = _run_agent_loop(client, connection)

    tool_results = client.messages.calls[1]["messages"][-1]["content"]
    assert [r["content"] for r in tool_results] == ['{"a": 1}', '{"a": 1}']
    assert metrics["lookup"]["count"] == 2
    assert len(metrics["lookup"]["durations"]) == 2
