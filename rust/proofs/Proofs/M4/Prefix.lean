import Proofs.M4.Rows
import Proofs.M4.RowSource

/-! Q-42 at the boundary with the live counted semantics. Prefix execution
is abstract. It may fail, succeed with effects, or be incomplete. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel

theorem first_at {xs : KatLang.RootRowInputs} {i : Nat} {ns : List KatLang.Ident}
    (h : First xs i ns) (offset : Nat) :
    KatLang.RootRowInputs.firstRequiring?.go offset xs = some (offset+i,ns) := by
  induction i generalizing offset xs with
  | zero =>
    obtain ⟨hit,ne,_⟩ := h
    cases xs with
    | nil => simp at hit
    | cons x xs =>
      simp at hit
      subst x
      cases ns with
      | nil => contradiction
      | cons => rfl
  | succ i ih =>
    obtain ⟨hit,ne,prior⟩ := h
    have e := prior 0 (Nat.zero_lt_succ i)
    cases xs with
    | nil => simp at hit
    | cons x xs =>
      simp at e
      subst x
      have tail : First xs i ns :=
        ⟨by simpa using hit,ne,fun j lt => by simpa using prior (j+1) (Nat.succ_lt_succ lt)⟩
      rw [KatLang.RootRowInputs.firstRequiring?.go,ih tail]
      congr 2
      omega

theorem first_written (r : exposure.rows.RowInputs) (spell : graph.Name → KatLang.Ident)
    {ns : List graph.Name} (atRow : First (r.names.val.map (·.val)) r.first.val ns) :
    First (written r spell) r.first.val (ns.map spell) := by
  obtain ⟨hit,ne,prior⟩ := atRow
  have asMap : written r spell = (r.names.val.map (·.val)).map (List.map spell) := by
    simp [written,Function.comp_def]
  rw [asMap]
  refine ⟨by rw [List.getElem?_map,hit];rfl,by simpa using ne,?_⟩
  intro j lt
  rw [List.getElem?_map,prior j lt]
  rfl

theorem before (e : exposure.Exposure) {g : graph.Graph} {root : graph.Instance}
    {a : graph.Algorithm} {r : exposure.rows.RowInputs}
    (read : g.bodies.val[root.val]? = some a)
    (stored : e.rows = some r) (now : Current r root a)
    {d : Access.Network} (table : RowTable g root a d)
    {spell : graph.Name → KatLang.Ident} {wired : KatLang.Algorithm}
    (source : Decodes e g root spell wired) {v : alloc.vec.Vec graph.Pattern}
    (params : g.patterns.val[a.parameters.val]? = some v) {flat needs}
    (tree : Patterns.Expansion g v.val flat)
    (required : Required (Patterns.binders flat) needs d.rows.length (r.names.val.map (·.val)))
    {ns : List graph.Name} (atRow : First (r.names.val.map (·.val)) r.first.val ns) :
    Paired g root a d e spell wired ∧ Names g spell r ∧
    exposure.rows.Exposure.gate e g root = .ok (.Before r.first) ∧
    KatLang.rootRowGate? wired (written r spell) =
      some (wired.output.take r.first.val,ns.map spell) := by
  obtain ⟨b,run,h⟩ := check r read
  have yes := h.mpr now
  subst b
  have inferred := now.2.2.2.2.2.1
  have pairs := paired table source read inferred
  have spelled := decoded_names source read inferred params tree required
  refine ⟨pairs,spelled,by simp [exposure.rows.Exposure.gate,stored,run],?_⟩
  obtain ⟨_,_,len,count,_⟩ := pairs
  have size : r.names.val.length = wired.output.length := by
    simpa using required.2.1.trans (count.symm.trans len)
  have first : KatLang.RootRowInputs.firstRequiring? (written r spell) =
      some (r.first.val,ns.map spell) := by
    simpa [KatLang.RootRowInputs.firstRequiring?] using
      first_at (first_written r spell atRow) 0
  have ok : (written r spell).length = wired.output.length := by simp [written,size]
  simp [KatLang.rootRowGate?,ok,first]

open KatLang

theorem whole (α : Type) (run : Algorithm → EvalM CountedResult)
    (w : Algorithm) (s : EvalState) :
    (missingRootInputsWith (α := α) run w []).runState s =
      (.error (.unresolvedImplicitParams w.params),s) := by
  have no : rootRowGate? w [] = none := by
    simp [rootRowGate?,RootRowInputs.firstRequiring?,RootRowInputs.firstRequiring?.go]
  rw [missingRootInputsWith,no]
  rfl

theorem stop (α : Type) (run : Algorithm → EvalM CountedResult)
    (w : Algorithm) (s : EvalState) {rows : RootRowInputs} {ns : List Ident}
    (first : rootRowGate? w rows = some ([],ns)) :
    (missingRootInputsWith (α := α) run w rows).runState s =
      (.error (.unresolvedImplicitParams ns),s) := by
  rw [missingRootInputsWith,first]
  rfl

theorem previous (α : Type) (run : Algorithm → EvalM CountedResult)
    (w : Algorithm) (s : EvalState) {rows : RootRowInputs} {ns : List Ident} {x xs}
    (first : rootRowGate? w rows = some (x::xs,ns)) :
    (missingRootInputsWith (α := α) run w rows).runState s =
      match (run (w.withOutput (x::xs))).runState s with
      | (.ok _,s') => (.error (.unresolvedImplicitParams ns),s')
      | (.error failure,s') => (.error failure,s')
      | (.incomplete,s') => (.incomplete,s') := by
  rw [missingRootInputsWith,first]
  simp only [Bind.bind,EvalM.bind, EvalM.error]
  cases (run (w.withOutput (x::xs))).runState s with
  | mk outcome state => cases outcome <;> rfl

end RustM4.Rows
