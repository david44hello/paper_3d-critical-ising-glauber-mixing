# Cryptographic Timestamp Proof — paper_3d-critical-ising-glauber-mixing (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-critical-ising-glauber-mixing (v3)`
- **Proof Package Generated:** `2026-12-23 03:31:21 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `d56fc7450b2afa0c2d4c6cb242937e3451c2c50886a750a38b89caa7973860dd`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:31:15 UTC** (signed by DigiCert, serial `0x66ED59F97BE7E966649FDE5BF72962EB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:31 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_critical_ising_glauber_mixing_v3_frozen.pdf` | 473,900 | `1cb2a52329860e8482c2d6d7a686875195a885d0f781b37d8a1cfe7731da8f77` |
| `3d_critical_ising_glauber_mixing_v3.tex` | 59,691 | `0e33f3c9e0abcce2fca44ef0d34d18c66bc7d5ff418dab58a9b0c99a45989a71` |
| `3d_critical_ising_glauber_mixing_v3_source.zip` | 22,396 | `7ccd5cd8756dd1c6a58bec53536969dc123a72c51ed2071ad55be9fb5f5b7b4e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `d56fc7450b2afa0c2d4c6cb242937e3451c2c50886a750a38b89caa7973860dd`) at **`2026-12-23 03:31:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_critical_ising_glauber_mixing_v3_frozen.pdf.tsr` certifies `3d_critical_ising_glauber_mixing_v3_frozen.pdf` (SHA-256 `1cb2a52329860e8482c2d6d7a686875195a885d0f781b37d8a1cfe7731da8f77`) at **`2026-12-23 03:31:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `d56fc7450b2afa0c2d4c6cb242937e3451c2c50886a750a38b89caa7973860dd`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_critical_ising_glauber_mixing_v3_frozen.pdf.ots` certifies `3d_critical_ising_glauber_mixing_v3_frozen.pdf` (SHA-256 `1cb2a52329860e8482c2d6d7a686875195a885d0f781b37d8a1cfe7731da8f77`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:31 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550685
- **GitHub:** https://github.com/david44hello/paper_3d-critical-ising-glauber-mixing/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550685`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-critical-ising-glauber-mixing/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-critical-ising-glauber-mixing`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_critical_ising_glauber_mixing_v3_frozen.pdf` and `3d_critical_ising_glauber_mixing_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
