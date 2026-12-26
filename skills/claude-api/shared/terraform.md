# Terraform Provider

In a project that doesn't already use Terraform, `ant apply` is the recommended way to manage Managed Agents resources (`shared/anthropic-cli.md`).

The provider is in beta, so expect breaking changes. For setup and how each resource behaves, start at the [Terraform provider docs](https://platform.claude.com/docs/en/cli-sdks-libraries/sdks/terraform.md) and follow their links. Take arguments from each resource's page on the [Terraform Registry](https://registry.terraform.io/providers/anthropics/anthropic/latest/docs) or in `docs/resources/` in the [provider's repository](https://github.com/anthropics/terraform-provider-anthropic), which also has working configurations in `examples/`. Don't copy API request bodies, because the shapes can differ: an agent's `tools` entries are keyed by type, as in `{ agent_toolset_20260401 = {} }`.

## Provider block

```hcl
terraform {
  required_providers {
    anthropic = {
      source  = "anthropics/anthropic"
      version = "~> 0.3.0" # replace with the newest minor version on the Registry
    }
  }
}

variable "organization_id" {
  type = string
}

provider "anthropic" {
  organization_id = var.organization_id
}
```

- Only `anthropics/anthropic` is official. A provider runs with the user's credentials, so don't accept a look-alike. Each module that uses the provider repeats this `required_providers` entry (without `version`, which belongs in the root), or `terraform init` tries `hashicorp/anthropic` instead and stops.
- Use Terraform 1.11 or later, which write-only secrets need, and commit `.terraform.lock.hcl`.
- On the Claude API `organization_id` is required, and only the provider block sets it, so pass it through a declared variable (`TF_VAR_organization_id`). The ID is the UUID on the Claude Console's Organization settings page, which `ant auth status` also shows after a login. `workspace_id` is optional and doesn't choose the workspace: the credential does, and the provider stops if the two differ. The exception, from provider 0.2.0, is an API key (not an Admin API key) that isn't scoped to a workspace, which acts in the one `workspace_id` names.
- For Claude Platform on AWS, set `platform = "aws"`, `aws_region`, `aws_account_id` and `workspace_id`. For Claude Models on Google Cloud (Anthropic managed), set `platform = "google_cloud"`, `google_cloud_project` and `workspace_id`. On both platforms, `organization_id` and `profile` are refused, the provider uses the cloud's credentials instead of those below, and fewer resources are available: see the Terraform provider docs.
- For [Claude Managed Agents on Amazon Bedrock](https://platform.claude.com/docs/en/managed-agents/amazon-bedrock.md), set `platform = "bedrock"`, `aws_region` and `aws_account_id`, leave out `organization_id`, and use only the Amazon Bedrock types listed below. Unset `AWS_BEARER_TOKEN_BEDROCK`, or the provider stops. Run Terraform as an IAM role, not an IAM user. An agent's model is an inference profile ID, such as `us.anthropic.claude-sonnet-5-5`. For the agent to use a memory store, add `{ memory_toolset_20261030 = {} }` to its `tools`.

## Credentials on the Claude API

- **In a pipeline,** use a Workload Identity Federation profile, selected with `ANTHROPIC_PROFILE`. Don't use the federation environment variables (`ANTHROPIC_FEDERATION_RULE_ID` and the others) in its place: they fail where the API accepts an identity token only once, as on GitHub Actions by default, because `terraform apply` connects twice and a profile saves the access token for the second connection.
- **At a terminal,** have the user sign in with `ant auth login` (`shared/anthropic-cli.md`).
- **Use an API key** only if neither of those works. Keep keys and tokens out of the provider block: a saved plan would hold them.
- **An exported `ANTHROPIC_API_KEY` or `ANTHROPIC_AUTH_TOKEN`** silently beats every profile, unless the block sets `profile`. The [Terraform provider docs](https://platform.claude.com/docs/en/cli-sdks-libraries/sdks/terraform/behavior#credential-lookup-order) have the full lookup order.
- **Organization resources** need an organization-level credential, such as `ant auth login --profile admin --scope org:admin --base-url https://api.anthropic.com`, which works only for an organization admin and also makes `admin` the active profile, so first note the one that `ant profile list` marks `*`. An existing profile keeps the base URL of its first login, so afterwards also run `ant profile set base_url https://api.anthropic.com --profile admin`. If `ANTHROPIC_BASE_URL` names a proxy or gateway, start each Terraform command with `env -u ANTHROPIC_BASE_URL`, or the provider can send the admin token there. A block using one can't set `workspace_id`, apart from the API key exception above. A login or federation profile without `org:admin` can't see service account or federation resources, so a plan, apply or destroy that reaches them stops with an error and keeps them in state. The error doesn't mean they're gone, so don't clear it with `terraform state rm`. Give the provider block that manages them a credential with `org:admin` and plan again: if any really are gone, the plan proposes to create them. In a pipeline, use a federation rule with the `org:admin` scope, which only the Claude Console can create, targeting a service account whose `organization_role` is `admin`. Of the organization types listed below, an Admin API key covers only workspaces, workspace members and external keys.
- **Managed Agents resources** need a credential that acts in one workspace: a plain `ant auth login`, a federation profile with the `workspace:developer` scope, a workspace-scoped API key, or an unscoped one with `workspace_id` set. After an admin login, run `ant profile activate <profile>` with the profile you noted, or with another workspace login if none or `admin` was marked. If there is no workspace login, run `ant auth login --profile default`.
- **For both kinds in one configuration,** when the workspace already exists, add a second provider block with `alias = "admin"`, `organization_id` and a `profile` that names the organization-level profile (`admin` after the login above), and set `provider = anthropic.admin` on each organization resource and data source. At a terminal, the block without an alias uses the active profile, so that must be the workspace login.

## Example: an agent and its environment

Where the API takes `{"type": "auto"}`, the provider takes `{ auto = {} }`. The toolset's `configs` entries are keyed by tool name. Under `auto` a call can pause until your client approves or denies it (`shared/managed-agents-client-patterns.md` Pattern 4).

```hcl
resource "anthropic_beta_environment" "dev" {
  name   = "my-dev-env"
  config = { cloud = { networking = { limited = {} } } } # add allowed_hosts, allow_package_managers or allow_mcp_servers only if the job needs them
}

resource "anthropic_beta_agent" "assistant" {
  name  = "Coding Assistant"
  model = { id = "claude-opus-5-6" }
  tools = [{
    agent_toolset_20260401 = {
      default_config = { permission_policy = { auto = {} } }
      configs = [
        { web_fetch = { enabled = false } },
        { web_search = { enabled = false } },
      ]
    }
  }]
}

output "agent_id" { value = anthropic_beta_agent.assistant.id }
output "environment_id" { value = anthropic_beta_environment.dev.id }
```

## Resources

| Kind | Types (the Registry lists the rest, and the data sources) |
| --- | --- |
| Managed Agents | `anthropic_beta_agent`, `anthropic_beta_environment`, `anthropic_beta_vault`, `anthropic_beta_vault_credential`, `anthropic_beta_memory_store`, `anthropic_beta_memory`, `anthropic_beta_deployment`, `anthropic_skill` |
| Managed Agents on Amazon Bedrock | `anthropic_beta_bedrock_agent`, `anthropic_beta_bedrock_memory_store`, `anthropic_beta_bedrock_memory` |
| Organization | `anthropic_workspace`, `anthropic_workspace_member`, `anthropic_service_account`, `anthropic_workspace_service_account`, `anthropic_federation_issuer`, `anthropic_federation_rule`, `anthropic_federation_rule_workspace`, `anthropic_external_key` |

- Terraform doesn't create sessions. The application starts them, or a deployment does on its schedule, so output the IDs a session needs.
- One `terraform apply` can't both create a workspace and manage Managed Agents resources in it, because the provider signs in before it plans and the credential decides the workspace. Split them into two configurations. Run the second with a credential for the new workspace, and set `workspace_id` in its provider block so the provider stops if the credential acts anywhere else. That credential can come from `ant auth login --profile <new name> --workspace-id <id>`, or from a federation rule the first configuration creates for that workspace. With a rule, the first configuration must also add the rule's service account to the workspace with `anthropic_workspace_service_account`.
- Show the user the plan first. Run `terraform apply` or `terraform destroy`, or turn protection off, only once they agree.
- [`deletion_protection`](https://platform.claude.com/docs/en/cli-sdks-libraries/sdks/terraform/behavior#deletion-protection) is on by default, but not every type has it. Destroying or replacing a protected resource fails until a separate apply turns protection off. Destroying a skill deletes every version. Destroying a workspace archives it for good and ends its API keys. For other types, see that page and the Registry.
- State keeps system prompts, memory content and inline skill files in plain text, so store it in an encrypted, access-controlled backend. Secrets go in write-only arguments, whose names end in `_wo`. Supply them from variables declared with `ephemeral = true`, set the matching `_wo_version`, and change it to send a new value.
