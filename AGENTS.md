# Writing

Always use the [Humanizer skill](.agents/skills/humanizer/SKILL.md) when
writing or revising prose for this project. This includes every chat reply
and progress update, proof summaries, commit
messages, documentation, and this file itself.

Never add comments or docstrings to Lean files.

Answer the question first. When introducing a concept, start with an example
the reader can follow. Keep the mathematical claims and their assumptions
intact.

# Shipping

Commit and push completed changes before ending each task unless the user
asks to hold them. Stage files by name and review the staged diff. Leave
unrelated work untouched.

Never commit or push Git hooks without explicit approval for those hook
changes. If a hook blocks a commit, keep the hook in place and report
what remains local.
