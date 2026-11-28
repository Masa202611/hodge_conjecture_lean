# GitHub Public Release & Zenodo DOI Guide (`hodge_conjecture_lean`)

## 1. Current Local Git Account Status (Pre-Push Inspection)

Before running any `git commit` or `git push`, we inspected your local git configuration:
- **Repository Remote**: **None configured** (`git remote -v` is empty).
- **Commits**: **None** (`No commits yet on master`).
- **Configured `user.name` / `user.email`**: **None configured** in local, global, or system git config (`credential.helper=manager` only at system git config).
- Notice that **no `git commit` or `git push` was executed automatically**, so you retain 100% control over which GitHub account and Windows Credential Manager token/SSH key you bind to this repository.

---

## 2. Step-by-Step Release Commands (Choose Your GitHub Account Safely)

### Step A — Bind Your Chosen GitHub Account Locally (Repo-Scoped Only)

Run these commands inside your local clone `<path-to>/hodge_conjecture_lean` (using `--local` keeps other projects on your PC untouched):

```powershell
cd <path-to>/hodge_conjecture_lean

# Verify what GitHub credential is currently cached (optional)
cmdkey /list | Select-String "github"

# Set author identity ONLY for this repository (bound to Masa202611)
git config --local user.name "Masa"
git config --local user.email "45511205+Masa202611@users.noreply.github.com"
```

> [!TIP]
> If you have multiple GitHub accounts on Windows with `credential.helper=manager`, either:
> - Use a GitHub CLI switch (`gh auth status` / `gh auth switch` or `gh auth login`) or repo-specific credential username (`git config --local credential.https://github.com.username Masa202611`), or
> - Use an SSH host alias (`git@github-masa202611:Masa202611/hodge_conjecture_lean.git`) in `~/.ssh/config`.

### Step B — Customize `CITATION.cff` Before Committing

[CITATION.cff](../../CITATION.cff) is pre-filled with author `Masa` and `https://github.com/Masa202611/hodge_conjecture_lean` (add your ORCID if desired before minting a Zenodo DOI).

### Step C — Initial Commit & Push

```powershell
git branch -M main
git add .
git status   # double-check no temporary logs/artifacts or .elan files are staged
git commit -m "Release v0.7.0: 23 verified Lean 4 modules, Mathlib4 HodgeStar TODO PR, and sl2 core"
git remote add origin https://github.com/Masa202611/hodge_conjecture_lean.git
git push -u origin main
```

### Step D — Verify CI Green Badge & Mint Zenodo DOI (Academic Citation)

1. Open the **Actions** tab on GitHub and wait for [Lean Action CI](../../.github/workflows/lean_action_ci.yml) (`lake build` + `lake env lean HodgeConjectureLean/Verify.lean`) to turn green.
2. Go to [Zenodo](https://zenodo.org/) → **GitHub** integration → toggle **`Masa202611/hodge_conjecture_lean`** ON.
3. On GitHub, click **Releases → Draft a new release**, create tag `v0.7.0`, publish it, and Zenodo will mint a **permanent citable DOI** automatically.
