import Std

namespace NDesktop

inductive ControlKind where
  | link
  | action
  deriving DecidableEq

structure Action (n : Nat) where
  id : String
  label : String
  primary : Bool
  destination : Fin n
  kind : ControlKind

structure Screen (n : Nat) where
  id : String
  heading : String
  texts : List String
  actions : List (Action n)

structure App (n : Nat) where
  title : String
  bundleID : String
  initial : Fin n
  screens : Vector (Screen n) n

-- Lean strings already contain valid UTF-8. Check ASCII controls directly
-- and C1 controls by their UTF-8 encoding (C2 followed by 80 through 9F).
-- This avoids decoding every character during kernel checking.
private def safeBytes (previousIsC2 : Bool) : List UInt8 → Bool
  | [] => true
  | byte :: rest =>
    let value := byte.toNat
    (value == 9 || value == 10 || decide (32 ≤ value ∧ value ≠ 127)) &&
      (!previousIsC2 || !decide (0x80 ≤ value ∧ value < 0xA0)) &&
      safeBytes (value == 0xC2) rest

def cText (text : String) : Bool :=
  safeBytes false text.toByteArray.data.toList

def nonblank (text : String) : Bool :=
  cText text &&
    text.toByteArray.data.toList.any (fun byte => byte != 32 && byte != 9 && byte != 10)

def validAction (action : Action n) : Bool :=
  nonblank action.id && nonblank action.label &&
    (if action.kind = .link then !action.primary else true)

def validScreen (screen : Screen n) : Bool :=
  nonblank screen.id && nonblank screen.heading && screen.texts.all cText &&
    screen.actions.all validAction &&
    decide ((screen.actions.map Action.id).Nodup) &&
    decide (screen.actions.countP Action.primary ≤ 1)

def valid (app : App n) : Bool :=
  nonblank app.title && nonblank app.bundleID &&
    app.screens.toList.all validScreen &&
    decide ((app.screens.toList.map Screen.id).Nodup)

def advertised (app : App n) (state : Fin n) : List (Action n) :=
  (app.screens.get state).actions

def control (app : App n) (state : Fin n) (event : String) : Option (Action n) :=
  (advertised app state).find? (fun action => action.id == event)

def dispatch (app : App n) (state : Fin n) (event : String) : Option (Fin n) :=
  (control app state event).map Action.destination

def dispatchKind (app : App n) (state : Fin n) (event : String) (kind : ControlKind) :
    Option (Fin n) :=
  match control app state event with
  | none => none
  | some action => if action.kind = kind then some action.destination else none

def step (app : App n) (state : Fin n) (event : String) : Fin n :=
  (dispatch app state event).getD state

theorem unadvertised (app : App n) (state : Fin n) (event : String)
    (absent : ∀ action ∈ advertised app state, action.id ≠ event) :
    dispatch app state event = none := by
  have noMatch : (advertised app state).find? (fun action => action.id == event) = none := by
    apply List.find?_eq_none.mpr
    intro action member matched
    exact absent action member (by simpa using matched)
  simp [dispatch, control, noMatch]

theorem step_unadvertised (app : App n) (state : Fin n) (event : String)
    (absent : ∀ action ∈ advertised app state, action.id ≠ event) :
    step app state event = state := by
  simp [step, unadvertised app state event absent]

theorem dispatch_is_advertised (app : App n) (state : Fin n) (event : String)
    (next : Fin n) (moved : dispatch app state event = some next) :
    ∃ action ∈ advertised app state, action.id = event ∧ action.destination = next := by
  cases found : (advertised app state).find? (fun action => action.id == event) with
  | none => simp [dispatch, control, found] at moved
  | some action =>
    simp [dispatch, control, found] at moved
    exact ⟨action, List.mem_of_find?_eq_some found,
      by simpa using List.find?_some found, moved⟩

theorem dispatch_kind_is_advertised (app : App n) (state : Fin n) (event : String)
    (kind : ControlKind) (next : Fin n) (moved : dispatchKind app state event kind = some next) :
    ∃ action ∈ advertised app state,
      action.id = event ∧ action.kind = kind ∧ action.destination = next := by
  cases found : (advertised app state).find? (fun action => action.id == event) with
  | none => simp [dispatchKind, control, found] at moved
  | some action =>
    by_cases kindMatches : action.kind = kind
    · simp [dispatchKind, control, found, kindMatches] at moved
      exact ⟨action, List.mem_of_find?_eq_some found,
        by simpa using List.find?_some found, kindMatches, moved⟩
    · simp [dispatchKind, control, found, kindMatches] at moved

theorem dispatch_kind_mismatch (app : App n) (state : Fin n) (event : String)
    (kind : ControlKind) (action : Action n) (found : control app state event = some action)
    (mismatch : action.kind ≠ kind) : dispatchKind app state event kind = none := by
  simp [dispatchKind, found, mismatch]

theorem step_in_bounds (app : App n) (state : Fin n) (event : String) :
    (step app state event).val < n :=
  (step app state event).isLt

theorem valid_screen_ids_unique (app : App n) (checked : valid app = true) :
    (app.screens.toList.map Screen.id).Nodup := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact checked.2

theorem valid_screen_actions (app : App n) (checked : valid app = true)
    (screen : Screen n) (member : screen ∈ app.screens.toList) :
    (screen.actions.map Action.id).Nodup ∧ screen.actions.countP Action.primary ≤ 1 := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at checked
  have screenChecked := checked.1.2 screen member
  simp only [validScreen, Bool.and_eq_true, decide_eq_true_eq] at screenChecked
  exact ⟨screenChecked.1.2, screenChecked.2⟩

theorem valid_links_are_secondary (app : App n) (checked : valid app = true)
    (screen : Screen n) (screenMember : screen ∈ app.screens.toList)
    (action : Action n) (actionMember : action ∈ screen.actions)
    (link : action.kind = .link) : action.primary = false := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at checked
  have screenChecked := checked.1.2 screen screenMember
  simp only [validScreen, Bool.and_eq_true, List.all_eq_true] at screenChecked
  have actionChecked := screenChecked.1.1.2 action actionMember
  simp [validAction, link, Bool.and_eq_true] at actionChecked
  exact actionChecked.2

private def octal (byte : UInt8) : String :=
  let value := byte.toNat
  "\\" ++ toString (value / 64) ++ toString (value / 8 % 8) ++ toString (value % 8)

private def literal (text : String) : String :=
  "\"" ++ String.join (text.toUTF8.data.toList.map octal) ++ "\""

private def actionRow (action : Action n) : String :=
  "    { " ++ literal action.id ++ ", " ++ literal action.label ++ ", " ++
    (if action.primary then "1" else "0") ++ ", " ++ toString action.destination.val ++ ", " ++
    (if action.kind = .link then "1" else "0") ++ " }"

private def textTableName (i : Nat) : String :=
  "n_texts_" ++ toString i

private def textTable (screen : Screen n) (i : Nat) : String :=
  if screen.texts.isEmpty then ""
  else "static const char *const " ++ textTableName i ++ "[] = {\n" ++
    String.intercalate ",\n" (screen.texts.map fun text => "    " ++ literal text) ++ "\n};\n"

private def actionTableName (i : Nat) : String :=
  "n_actions_" ++ toString i

private def actionTable (screen : Screen n) (i : Nat) : String :=
  if screen.actions.isEmpty then ""
  else "static const NDesktopAction " ++ actionTableName i ++ "[] = {\n" ++
    String.intercalate ",\n" (screen.actions.map actionRow) ++ "\n};\n"

private def screenRow (screen : Screen n) (i : Nat) : String :=
  "    { " ++ literal screen.id ++ ", " ++ literal screen.heading ++ ", " ++
    (if screen.texts.isEmpty then "NULL" else textTableName i) ++ ", " ++
    toString screen.texts.length ++ ", " ++
    (if screen.actions.isEmpty then "NULL" else actionTableName i) ++ ", " ++
    toString screen.actions.length ++ " }"

-- The build invokes this entry point only after Lean checks its concrete
-- application's proof. The C table comes from that same application value.
def renderC (app : App n) (_checked : valid app = true) : String :=
  let screens := app.screens.toList.zipIdx
  "#include \"n_desktop.h\"\n\n" ++
    String.join (screens.map fun (screen, i) => textTable screen i ++ actionTable screen i) ++
    "\nstatic const NDesktopScreen n_screens[] = {\n" ++
    String.intercalate ",\n" (screens.map fun (screen, i) => screenRow screen i) ++
    "\n};\n\nconst NDesktopModel n_desktop = { " ++ literal app.title ++ ", " ++
    literal app.bundleID ++ ", " ++ toString app.initial.val ++ ", n_screens, " ++
    toString n ++ " };\n"

end NDesktop
