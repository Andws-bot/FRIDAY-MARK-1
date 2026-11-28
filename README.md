# FRIDAY — MARK 10

A Windows desktop assistant with a CustomTkinter interface, Groq-compatible AI access,
voice features, hand-gesture controls, local file utilities, and optional phone QR access.

## Requirements

- Windows 10 or Windows 11
- Python 3.11 (recommended)
- Internet connection for AI and online features
- A Groq API key for AI chat
- Microphone/camera only for the corresponding optional features

## Setup (Windows PowerShell)

Open PowerShell in this project folder and run:

```powershell
py -3.11 -m venv .venv
.\.venv\Scripts\Activate.ps1
python -m pip install --upgrade pip
python -m pip install -r requirements.txt
```

If PowerShell blocks activation, use this command for the current terminal session:

```powershell
Set-ExecutionPolicy -Scope Process -ExecutionPolicy Bypass
.\.venv\Scripts\Activate.ps1
```

## Configure the Groq API key

The application reads `GROQ_API_KEY` from the Windows environment. Do not paste your
real key into `friday.py`, and do not commit it to GitHub.

For the current PowerShell window:

```powershell
$env:GROQ_API_KEY = "YOUR_GROQ_API_KEY"
```

Then start FRIDAY:

```powershell
python friday.py
```

To set the key persistently for your Windows user, run:

```powershell
[Environment]::SetEnvironmentVariable("GROQ_API_KEY", "YOUR_GROQ_API_KEY", "User")
```

Restart PowerShell after setting it persistently. You can create a key from your Groq
account dashboard. The app uses the OpenAI-compatible Groq endpoint.

## Optional features

Some features need extra hardware, permissions, or accounts:
- Camera / hand tracking: allow camera access in Windows.
- Voice input: microphone access is required.
- Text-to-speech: Windows speech voices must be available.
- Hugging Face features: configure the relevant token in the environment if prompted.
- Phone QR remote: phone and PC should be on the same reachable network; Windows Firewall
  may ask whether to allow the local connection.

If a feature's optional package is missing, some app features may be unavailable.

## Upload this project to GitHub

1. Sign in at https://github.com and click **New repository**.
2. Give the repository a name, for example `FRIDAY-MARK-10`.
3. Choose **Public** or **Private**. Private is a good default while you are learning.
4. Do not add a README or license on GitHub if you are uploading this folder as-is.
5. Extract this ZIP file on your PC.
6. Open the extracted `FRIDAY-MARK-10` folder in File Explorer.
7. Open a terminal in that folder and run:

```powershell
git init
git add .
git status
git commit -m "Initial FRIDAY MARK 10 project"
git branch -M main
git remote add origin https://github.com/YOUR-USERNAME/FRIDAY-MARK-10.git
git push -u origin main
```

Replace `YOUR-USERNAME` with your GitHub username and use the repository URL GitHub
shows you. GitHub may ask you to sign in through a browser.

### Before pushing

Run `git status` and confirm that `.env`, API keys, `friday_data/`, and personal files
are not listed. `.gitignore` is included to help prevent accidental uploads. If you
ever committed a real API key, revoke/rotate it immediately; deleting it in a later
commit does not remove it from Git history.

## Notes

- `friday_data/` is created by the app at runtime and is intentionally excluded from Git.
- This package contains the supplied Python application and project setup files.
- Review third-party package licenses and the source code's licensing before redistributing.
- The app was syntax-checked while packaging, but has not been run on your specific PC.
