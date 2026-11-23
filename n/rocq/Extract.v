(* Reify kernel terms, never the notation printed for a library. *)
From Ltac2 Require Import Ltac2 Env Message List Array String.

From Stdlib Require PeanoNat.

Module NExport.
Ltac2 reject () := Control.zero (Tactic_failure None).
Ltac2 number (i : int) := Message.to_string (Message.of_int i).
(* Compare global references, independent of notation and universe instances. *)
Ltac2 same (a : constr) (b : constr) :=
  match Constr.Unsafe.kind a with
  | Constr.Unsafe.Constant x _ =>
      match Constr.Unsafe.kind b with
      | Constr.Unsafe.Constant y _ => Constant.equal x y | _ => false end
  | Constr.Unsafe.Ind x _ =>
      match Constr.Unsafe.kind b with
      | Constr.Unsafe.Ind y _ => Ind.equal x y | _ => false end
  | _ => Constr.equal a b
  end.
Ltac2 natural ty := Bool.or (same ty constr:(nat))
                              (same ty constr:(PeanoNat.Nat.t)).

Ltac2 rec expression (env : string option list) (term : constr) :=
  let go := fun arg => expression env arg in
  match Constr.Unsafe.kind term with
  | Constr.Unsafe.Rel i =>
      match List.nth env (Int.sub i 1) with Some var => var | None => reject () end
  | Constr.Unsafe.Prod binder body =>
      let ty := Constr.Binder.type binder in
      let id := number (List.length env) in
      let bind := fun sort =>
        let inner := expression (Some (String.app "v" id) :: env) body in
        String.concat " " [inner; String.app sort id] in
      if Constr.equal ty constr:(Prop) then bind "P"
      else if natural ty then bind "N"
      else String.concat " " [go ty; expression (None :: env) body; "imp"]
  | Constr.Unsafe.App f args =>
      let arg := fun i => Array.get args i in
      let unary := fun op => String.concat " " [go (arg 0); op] in
      let binary := fun op => String.concat " " [go (arg 0); go (arg 1); op] in
      match Array.length args with
      | 1 =>
        if same f constr:(not) then unary "not"
        else if same f constr:(S) then unary "succ" else reject ()
      | 2 =>
        if same f constr:(and) then binary "and"
        else if same f constr:(or) then binary "or"
        else if same f constr:(iff) then binary "iff"
        else if Bool.or (same f constr:(Corelib.Init.Nat.add)) (same f constr:(PeanoNat.Nat.add)) then binary "add"
        else if Bool.or (same f constr:(Corelib.Init.Nat.mul)) (same f constr:(PeanoNat.Nat.mul)) then binary "mul"
        else if Bool.or (same f constr:(Corelib.Init.Nat.sub)) (same f constr:(PeanoNat.Nat.sub)) then binary "sub"
        else if Bool.or (same f constr:(Corelib.Init.Nat.pow)) (same f constr:(PeanoNat.Nat.pow)) then binary "pow"
        else if same f constr:(le) then binary "le"
        else if same f constr:(lt) then binary "lt" else reject ()
      | 3 =>
        if same f constr:(@eq) then
          (if natural (arg 0) then
             String.concat " " [go (arg 1); go (arg 2); "eq"]
           else reject ())
        else reject ()
      | _ => reject ()
      end
  | _ =>
      if Constr.equal term constr:(True) then "true"
      else if Constr.equal term constr:(False) then "false"
      else if Constr.equal term constr:(O) then "zero" else reject ()
  end.

Ltac2 export (c : constr) :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.Constant constant _ =>
    let path := String.concat "." (List.map Ident.to_string (Env.path (Std.ConstRef constant))) in
    Control.plus
      (fun () =>
        let formula := expression [] (Constr.type c) in
        Message.print (Message.of_string (String.concat " " ["NFORM"; path; formula])))
      (fun _ => ())
  | _ => ()
  end.
End NExport.
