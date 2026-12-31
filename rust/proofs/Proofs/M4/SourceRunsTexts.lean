import Proofs.M4.SourceRunsReports
import Relations.Encoding

/-! Texts of the runs. The kernel cannot read the units of a written string
quickly, so a command splits it at the joins and reads each literal once. -/

open Lean Elab Command Meta

namespace RustM4.SourceRuns

open Aeneas.Std

/-- The units of a text as plain numbers. -/
def Spelled (s : String) (l : List Nat) : Prop := (RustM2.Encoding.units s).map (·.val) = l

theorem spelled_literal (s : String) (cs : List Char) (l : List Nat) (h : s = String.ofList cs)
    (k : (cs.flatMap RustM2.Encoding.utf16).map (·.val) = l) : Spelled s l := by
  subst h; unfold Spelled RustM2.Encoding.units
  rw [String.toList_ofList]; exact k

theorem spelled_append (a b : String) (l k : List Nat) (h : Spelled a l) (t : Spelled b k) :
    Spelled (a ++ b) (l ++ k) := by
  unfold Spelled RustM2.Encoding.units at *
  rw [String.toList_append,List.flatMap_append,List.map_append,h,t]

theorem spelled_last (s a : String) (l : List Nat) (h : Spelled a l) : Spelled
    (String.intercalate s [a]) l := by
  rw [String.intercalate_singleton]; exact h

theorem spelled_join (s a b : String) (r : List String) (l k m : List Nat) (h : Spelled a l) (t : Spelled s k)
    (u : Spelled (String.intercalate s (b :: r)) m) :
    Spelled (String.intercalate s (a :: b :: r)) (l ++ k ++ m) := by
  rw [String.intercalate_cons_cons]; exact spelled_append _ _ _ _ (spelled_append _ _ _ _ h t) u

theorem spelled_length (s : String) (l : List Nat) (h : Spelled s l) {n : Nat} (k : l.length = n) :
    (RustM2.Encoding.units s).length = n := by rw [← k,← h,List.length_map]

theorem small_text (l : List Nat) (n : Nat) (h : l.length = n) (k : Nat.ble n 4294967295 = true) :
    l.length ≤ 4294967295 := by rw [h]; exact Nat.le_of_ble_eq_true k

theorem nums_items {ty : UScalarTy} (l : List (UScalar ty)) : Items Num (l.map (·.val)) l := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact Items.cons (R := Num) _ _ (rfl : a.val = a.val) _ _ ih

theorem Spelled.nums {s : String} {l : List Nat} (h : Spelled s l) :
    Items Num l (RustM2.Encoding.units s) := by
  subst h; exact nums_items _

namespace Write

def natsOf (l : List Nat) : Expr :=
  let nat := Expr.const ``Nat []
  l.foldr (fun n e => mkApp3 (.const ``List.cons [.zero]) nat (mkRawNatLit n) e)
    (.app (.const ``List.nil [.zero]) nat)

def charsOf (l : List Char) : Expr :=
  let char := Expr.const ``Char []
  l.foldr (fun n e => mkApp3 (.const ``List.cons [.zero]) char
      (.app (.const ``Char.ofNat []) (mkRawNatLit n.toNat)) e)
    (.app (.const ``List.nil [.zero]) char)

def unitsOf (c : Char) : List Nat :=
  if c.toNat < 65536 then [c.toNat]
  else [55296 + (c.toNat - 65536) / 1024,56320 + (c.toNat - 65536) % 1024]

/-- The units of a closed string, as numbers and as a term, with the proof. The term keeps the
joins of the string. -/
def spell : Nat → Expr → MetaM (List Nat × Expr × Expr)
  | 0, _ => throwError "text too deep"
  | .succ n, e => do
    let literal (s : String) : List Nat × Expr × Expr :=
      let cs := s.toList
      let l := cs.flatMap unitsOf
      let ls := natsOf l
      (l,ls,mkAppN (.const ``spelled_literal []) #[e,charsOf cs,ls,
        mkApp2 (.const ``Eq.refl [.succ .zero]) (.const ``String []) e,
        mkApp2 (.const ``Eq.refl [.succ .zero]) (.app (.const ``List [.zero]) (.const ``Nat [])) ls])
    let join (a b : Expr) : MetaM Expr := mkAppM ``HAppend.hAppend #[a,b]
    match e with
    | .lit (.strVal s) => return literal s
    | _ =>
    if e.isAppOfArity ``HAppend.hAppend 6 then
      let a := e.appFn!.appArg!; let b := e.appArg!
      let (l,l',p) ← spell n a
      let (k,k',q) ← spell n b
      return (l ++ k,← join l' k',mkAppN (.const ``spelled_append []) #[a,b,l',k',p,q])
    if e.isAppOfArity ``toString 3 then
      if let some i ← evalNat e.appArg! then return literal (toString i)
    if e.isAppOfArity ``String.intercalate 2 then
      let s := e.appFn!.appArg!
      let l ← whnfD e.appArg!
      unless l.isAppOfArity ``List.cons 3 do throwError "unreadable list {l}"
      let a := l.appFn!.appArg!
      let (u,u',p) ← spell n a
      let r ← whnfD l.appArg!
      unless r.isAppOfArity ``List.cons 3 do
        return (u,u',mkAppN (.const ``spelled_last []) #[s,a,u',p])
      let (v,v',q) ← spell n s
      let (w,w',t) ← spell n (mkApp2 (.const ``String.intercalate []) s r)
      return (u ++ v ++ w,← join (← join u' v') w',
        mkAppN (.const ``spelled_join []) #[s,a,r.appFn!.appArg!,r.appArg!,u',v',w',p,q,t])
    let some e' ← (do
        let c ← whnfCore e
        if c != e then return some c
        unfoldDefinition? e) | throwError "unreadable text {e}"
    spell n e'

end Write

/-- `copy_text f := s` adds the units of `s` as `KernelRuns.text.f` with the proof. -/
elab "copy_text " f:ident " := " s:term : command => liftTermElabM do
  let e ← Term.elabTermEnsuringType s (some (.const ``String []))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let (l,_,p) ← Write.spell 10000 e
  let nm := `KernelRuns.text ++ f.getId
  let nats := Expr.app (.const ``List [.zero]) (.const ``Nat [])
  addDecl (.defnDecl { «name» := nm, levelParams := [], type := nats, value := Write.natsOf l,
                       hints := .abbrev, safety := .safe })
  addDecl (.thmDecl { «name» := .str nm "same", levelParams := [],
                      type := mkApp2 (.const ``Spelled []) e (.const nm []), value := p })
  let size := mkRawNatLit l.length
  let nat := Expr.const ``Nat []
  addDecl (.defnDecl { «name» := .str nm "size", levelParams := [], type := nat, value := size,
                       hints := .abbrev, safety := .safe })
  addDecl (.thmDecl { «name» := .str nm "length", levelParams := [],
                      type := mkApp3 (.const ``Eq [.succ .zero]) nat (mkApp2 (.const ``List.length [.zero])
                        (← Meta.mkAppM ``UScalar #[.const ``UScalarTy.U16 []]) (.app (.const ``RustM2.Encoding.units []) e))
                        (.const (.str nm "size") []),
                      value := mkApp5 (.const ``spelled_length []) e (.const nm []) (.const (.str nm "same") []) size
                        (mkApp2 (.const ``Eq.refl [.succ .zero]) nat size) })
  addDecl (.thmDecl { «name» := .str nm "small", levelParams := [],
                      type := ← Meta.mkLe (mkApp2 (.const ``List.length [.zero]) nat (.const nm [])) (mkNatLit 4294967295),
                      value := mkApp4 (.const ``small_text []) (.const nm []) size
                        (mkApp2 (.const ``Eq.refl [.succ .zero]) nat size)
                        (mkApp2 (.const ``Eq.refl [.succ .zero]) (.const ``Bool []) (.const ``Bool.true [])) })

end RustM4.SourceRuns
