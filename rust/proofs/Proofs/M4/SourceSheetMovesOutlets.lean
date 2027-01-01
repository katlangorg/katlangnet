import Proofs.M4.SourceSheetMovesInputs

/-! A single row function for body outputs and call arguments.
Uniqueness for nonempty rows follows from the holder of any one
element. Empty containers are shared freely and never move. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

open Configured.SourceSettling (Placed)
open SourceImage.Discovery (Job)

variable {o : Opening} {s : Settled o} {q : Detected o} {d : Cast}

inductive Outlet (s : Settled o) : Job → graph.Rows → Prop where
  | root : Outlet s (.body 0#usize) o.x.output
  | body {d : Cast} : o.c = some d → Outlet s (.body d.prop.body) d.proc.output
  | call {i : graph.Node} {e c r} : Placed s.u i → o.l.program.nodes.val[i.val]? = some e →
      e.term = .Call c r → Outlet s (.row i) r

theorem Outlet.sole {p z} (first : Outlet s p r) (second : Outlet s z r)
    (row : Bundle o.l.program r xs) (hit : n ∈ xs) : p = z := by
  obtain ⟨_,up,own⟩ := (parents s).2
  suffices ∀ j, Outlet s j r → up n = some j from
    Option.some.inj ((this _ first).symm.trans (this _ second))
  intro j out
  cases out with
  | root =>
    rw [same_row row (way o).output,List.mem_singleton] at hit
    subst n
    exact own.top.2
  | body eq =>
    rw [same_row row (inner eq).1.out,List.mem_singleton] at hit
    subst n
    exact (own.inner _ eq).2
  | @call i _ _ _ here get form =>
    have live := placed_live (s := s) own here
    obtain ⟨l,at_,mem⟩ := here
    have tame := s.order.2.2.2.2.nodes l at_ i mem
    exact (own.step i live tame n (by rw [kids_call get form row]; exact List.mem_cons_of_mem _ hit)).2

def port (h : graph.Graph) (f : graph.Node → graph.Node) : Job → Option graph.Rows
  | .rest _ _ => none
  | .body i => h.bodies.val[i.val]?.map graph.Algorithm.output
  | .row i => do
    let x ← h.nodes.val[(f i).val]?
    match x.term with
    | .Call _ args => some args
    | _ => none

def Delivers (q : Detected o) (r t : graph.Rows) :=
  ∃ p, Outlet q.toSettled p r ∧ port q.h (dest q.map) p = some t

theorem Tour.delivers (pass : Tour q) {p} (outlet : Outlet q.toSettled p r) :
    ∃ t, port q.h (dest q.map) p = some t ∧ Carried o.l.program q.h (dest q.map) r t := by
  cases outlet with
  | root =>
    obtain ⟨t,get,moved⟩ := pass.first
    exact ⟨t,by simp only [port,get,Option.map_some],moved⟩
  | body eq =>
    obtain ⟨t,get,moved⟩ := pass.second _ eq
    exact ⟨t,by simp only [port,get,Option.map_some],moved⟩
  | call here get form =>
    obtain ⟨x,y,at_,hit,_,_,shape⟩ := pass.copies _ here
    cases Option.some.inj (at_.symm.trans get)
    rw [form] at shape
    obtain ⟨t,eq,row⟩ := shape
    exact ⟨t,by simp [port,hit,eq],row⟩

theorem Tour.carried (pass : Tour q) (out : Delivers q r t) :
    Carried o.l.program q.h (dest q.map) r t := by
  obtain ⟨_,use,delivered⟩ := out
  obtain ⟨_,read,row⟩ := pass.delivers use
  cases Option.some.inj (read.symm.trans delivered)
  exact row

theorem Tour.unique (pass : Tour q) {a b} (one : Delivers q r a)
    (two : Delivers q r b) : a = b := by
  obtain ⟨xs,row,_,same⟩ := pass.carried one
  obtain ⟨ys,other,_,same'⟩ := pass.carried two
  cases same_row other row
  cases xs with
  | nil => exact (same (by simp)).trans (same' (by simp)).symm
  | cons n xs =>
    obtain ⟨_,x,read⟩ := one
    obtain ⟨_,y,get⟩ := two
    cases x.sole y row List.mem_cons_self
    exact Option.some.inj (read.symm.trans get)

/-- A single total row map. Indices with no outlet keep their value. -/
noncomputable def target (q : Detected o) (r : graph.Rows) : graph.Rows := by
  classical
  exact if h : ∃ t, Delivers q r t then h.choose else r

theorem Tour.target (pass : Tour q) (to_ : Delivers q r t) :
    SourceSheetMoves.target q r = t := by
  classical
  have found : ∃ t, Delivers q r t := ⟨_,to_⟩
  rw [SourceSheetMoves.target,dite_eq_left found]
  exact pass.unique found.choose_spec to_

theorem Tour.still (pass : Tour q) (row : Bundle o.l.program r xs)
    (never : ∀ i ∈ xs, ¬Placed q.u i) :
    SourceSheetMoves.target q r = r ∧
      Bundle q.h r (xs.map (dest q.map)) := by
  have fixed : ∀ i ∈ xs, dest q.map i = i := by
    obtain ⟨v,get,rfl⟩ := row
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,edges,_⟩ := o.input
    intro i mem
    exact pass.fixed i (edges.rows v (List.mem_of_getElem? get) _ mem) (never _ mem)
  constructor
  · classical
    unfold SourceSheetMoves.target
    split
    · next done =>
      obtain ⟨_,get,_,quiet⟩ := pass.carried done.choose_spec
      cases same_row get row
      exact quiet fixed
    rfl
  rw [List.map_congr_left fixed]
  simpa using kept_row pass.growth.rows row

theorem Tour.empty (pass : Tour q) (row : Bundle o.l.program r []) :
    SourceSheetMoves.target q r = r := (pass.still row (by simp)).1

end RustM4.Sheet.SourceSheetMoves
