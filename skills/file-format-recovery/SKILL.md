---
name: file-format-recovery
description: >-
  Use when you need to infer the layout of a binary file format or local
  database from sample files, document fields and unknown regions, and verify
  a reader or migration against independent records.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: documents
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-file-format-recovery"
  source_revision: "rea-curation-20261204"
---
# Decode an unfamiliar file format

Use when old exports, save files or a local database are the only description of how records are stored.

1. Preserve the original samples. Record which application and version produced each one, along with any values the user already knows. For a live database, take a consistent snapshot using the application's export or database backup facility. A SQLite file copied during writes may be missing committed records held in its WAL.
2. Identify the outer format from its header and structure. A custom extension may wrap ZIP, SQLite, JSON or another documented format. Inspect its directory or schema with a suitable reader before inferring fields from individual bytes.
3. For an unknown region, compare two samples that differ in one known value. Keep a field table with offset or record path, raw examples, candidate meaning, byte order or encoding, and supporting comparisons. Try a different-length value to distinguish a fixed field from a length or offset. Preserve unexplained regions as opaque data.
4. When a reader or migration is requested, implement the smallest mapping that recovers the requested records. Verify boundaries and lengths before reading. Keep the source and destination separate and retain unmapped values where the destination permits it.
5. Try the interpretation on a sample you did not use to infer it. Compare record counts, stable identifiers and representative values with an independent export, application view or known fixture. Exercise a truncated record and report skipped records. If only one sample exists, identify the predictions that still need a second sample.

For example, two exports with different customer names can show where text begins. A third export with a longer non-ASCII name can distinguish a byte count from a character count and expose any shift in the following record.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
