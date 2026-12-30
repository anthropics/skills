---
name: message-format-recovery
description: >-
  Use when you need to reconstruct a message schema and exchange sequence from
  saved protocol transcripts or local fixtures. Validate an interoperable
  reader against independent exchanges.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: reasoning
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-message-format-recovery"
  source_revision: "rea-curation-20261204"
---
# Infer a message format for interoperability

Use when two components need to exchange data and the documentation is missing or incomplete. Start with supplied transcripts, saved messages, local fixtures or the application's existing diagnostic export.

1. Establish which component and version produced each sample and which operation it represents. Preserve direction, message order and boundaries. A chunk in a stream may contain part of a message or several messages.
2. Group successful examples by operation. Align a request with its corresponding response using a known identifier or ordering rule. Compare an exchange with a changed input, an empty result or an omitted optional value. Keep distinctions such as absent, null and zero visible.
3. Document each message with its direction, framing, fields, types or units, and when it can occur. Attribute each interpretation to a sample and mark tentative meanings. Use a schematic or sanitized example when a transcript contains private values.
4. If asked to build a reader or writer, use local fixtures for the comparison. Reserve an independent exchange for verification. For a stream, split one message across reads and combine two messages in one read. For a structured format, check missing optional fields and a version or field the implementation does not yet understand.
5. Return the schema or working adapter the user asked for, a representative exchange and the cases actually verified. When samples permit two interpretations, describe a specific local example that would distinguish them.

For example, a counter echoed by a reply could be a request ID or a sequence number. Two outstanding requests answered in the opposite order can distinguish the two interpretations.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
