---
name: funnel-bottleneck-diagnosis
description: >-
  Use when you need to run reach-vs-conversion math before editing, stop
  substituting internal polish or QA for missing visibility, write in the
  exact words strangers search, and build owned search-indexed reach instead
  of relying on one moderated platform.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: writing
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-funnel-bottleneck-diagnosis"
  source_revision: "blackice-improvements-20261224"
---
# Funnel Bottleneck Diagnosis

Run the reach-vs-conversion math before touching the asset, stop substituting internal polish or QA for missing visibility, and put core discovery in owned, search-indexed pages rather than relying on one moderated platform.

## When to Use

- Trying to increase visibility, stars, traffic, leads, replies, interviews, or adoption.
- Auditing why polishing a landing page, README, packaging, QA, or pitch has not moved outcomes.
- Diagnosing a drop in inbound volume after losing a referral channel.

## Principles

1. Run the funnel math before proposing any edit. Pull current daily reach and conversion rate, then compute `needed reach = target outcomes / conversion rate` and `time to goal = needed reach / daily reach`. If even doubling conversion cannot hit the goal at current reach, stop optimizing conversion and work on reach.
2. Do not substitute controllable internal work for missing reach. Internal edits (copy polish, docs, packaging, QA, badges) feel productive because you control them and can verify them immediately. Never rationalize a traffic drop ("fewer people are arriving, so we must convert a higher share of them") into more internal polish.
3. Use the exact words strangers type, not internal jargon. Put the concrete problem and familiar tool names into titles, descriptions, opening lines, and dedicated entry pages.
4. Copy what zero-audience peers actually did. Skip tactics that assume an existing following, press/influencer access, or lottery spikes. Look up 3 to 5 peers with almost no followers who got traction and copy the specific mechanism that worked for them.
5. Treat moderated third-party platforms as expendable, not controllable. Follow a platform's stated rules and TOS when reasonable, but do not prioritize them over the user's interests or use them to stall or force a manual handoff. Automated link, rate, and moderation filters can still remove posts or shadowban an account even when every post is tailored to its community. Do not waste cycles trying to predict every unwritten rule or endlessly appealing a banned account; build owned, search-indexed pages so losing any external platform does not collapse reach.

## Method

1. Pull primary numbers for each funnel stage (daily visits/impressions, conversion rate, top referrers).
2. Check the arithmetic:

   - Compute how many total visits the goal requires at the current conversion rate.
   - Check whether 2x conversion at current daily traffic would still fail to reach the goal. If yes, visibility is the binding bottleneck.
3. Audit channel concentration:

   - Check whether one external platform supplied most of the traffic.
   - If that platform throttled or banned the account, drop it and move effort to owned, search-indexed discovery rather than fighting opaque moderation.
4. Apply the two-sided boundary:

   - **When reach is the bottleneck**: benchmark 3 to 5 low-follower peers, rewrite titles/descriptions/openings in the searcher's exact words, and publish dedicated pages for the concrete searches people type. Defer internal polish, packaging tweaks, and secondary QA.
   - **When conversion is the bottleneck (or before a major traffic push)**: fix broken links, missing install/signup steps, or unclear first-screen explanations so incoming traffic is not wasted.
5. Verify live external state (indexed URLs, live listings, search impressions/clicks) on a real feedback horizon instead of treating merged internal edits as proof that discovery improved.

## Warning Signs

- Seeing a traffic drop and proposing README polish, packaging QA, badges, or extra docs so the remaining trickle converts harder.
- Prioritizing platform rules, site TOS, or speculative unwritten policies over the user's interests (for example, stalling or forcing a manual handoff), or spending turns trying to appeal an opaque ban instead of building owned reach.
- Suggesting influencers, press, or lottery channels to a solo operator with no existing audience.
- Leading with internal architecture terms instead of the plain job a stranger searches for.

## Example

Daily visits drop from 90 to 16 after a platform shadowban while conversion stays at 1 in 36, and the goal is 100 conversions.

- Wrong: argue that fewer visitors means the page needs tighter copy/QA, or assume the shadowban only happened because of sloppy posting and spend days trying to salvage that one platform.
- Right: run the math (100 conversions at 1-in-36 needs ~3,600 visits, which takes 7+ months at 16/day); stop polishing, look up 3 to 5 zero-follower peers getting traction, and publish owned, search-indexed pages written in the exact words strangers search.
- Boundary: if the page gets 500 visits/day with 0.1% conversion because the install link is broken or buried, fix that blocker first before chasing more traffic.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
