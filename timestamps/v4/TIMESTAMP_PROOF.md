# Cryptographic Timestamp Proof — paper_3d-critical-ising-glauber-mixing (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-critical-ising-glauber-mixing (v4)`
- **Proof Package Generated:** `2026-12-24 04:18:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6cc5ab12b6e8e8545147a82d0af9e390a597dac0111d2a00beba6838ecb3bf08`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 04:18:18 UTC** (signed by DigiCert, serial `0x39F50C44AAC7DE7B5B9D856A1FFC8CDB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 04:18 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_critical_ising_glauber_mixing_v4.pdf` | 471,364 | `35f34a37a68f81aa8cb23c2a684b41972beb87e23b6c3bcbf8bdd0db26f5e14e` |
| `3d_critical_ising_glauber_mixing_v4.tex` | 58,941 | `944dce71349a63a21d10d302f56d57ed4e7f05299d29eb26c92fde50aafe1431` |
| `3d_critical_ising_glauber_mixing_v4_source.zip` | 22,092 | `97e3c3a2e03b3b587cde8defe5344f5eba3a945276cff81d70b47920b4fc275a` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6cc5ab12b6e8e8545147a82d0af9e390a597dac0111d2a00beba6838ecb3bf08`) at **`2026-12-24 04:18:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_critical_ising_glauber_mixing_v4.pdf.tsr` certifies `3d_critical_ising_glauber_mixing_v4.pdf` (SHA-256 `35f34a37a68f81aa8cb23c2a684b41972beb87e23b6c3bcbf8bdd0db26f5e14e`) at **`2026-12-24 04:18:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6cc5ab12b6e8e8545147a82d0af9e390a597dac0111d2a00beba6838ecb3bf08`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_critical_ising_glauber_mixing_v4.pdf.ots` certifies `3d_critical_ising_glauber_mixing_v4.pdf` (SHA-256 `35f34a37a68f81aa8cb23c2a684b41972beb87e23b6c3bcbf8bdd0db26f5e14e`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25568056
- **GitHub:** https://github.com/david44hello/paper_3d-critical-ising-glauber-mixing/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25568056`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-critical-ising-glauber-mixing/tree/v4`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-critical-ising-glauber-mixing`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_critical_ising_glauber_mixing_v4.pdf` and `3d_critical_ising_glauber_mixing_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
