/-
Copyright (c) 2026 Jeremy Parker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy P Parker
-/
import MahlerChallenge

/-!
# Palomar challenge entry point

The canonical `comparator.json` entry is the Mathlib-only Mahler statement.
The `3^d` and full-flag statements are deliberately separate modules, each
with its own comparator configuration, because their statement-side object
definitions must not be imported together under the same public names.
-/
