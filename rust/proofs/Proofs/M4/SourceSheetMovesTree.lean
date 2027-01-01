import Proofs.M4.SourceSheetMovesLevels

/-! The two expression languages that occur in a survey. Every read
under the root is the callee of an actual call, including calls inside
spread arguments. The clause's single expression has no children. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

variable {o : Opening} {s : Settled o} {d : Cast}

inductive Outer (o : Opening) : graph.Node → Prop where
  | constant {n e w} : o.l.program.nodes.val[n.val]? = some e → Atom e.term w → Outer o n
  | callee {i : graph.Node} {n e d r} : o.c = some d → o.l.program.nodes.val[i.val]? = some e →
      e.term = .Call n r → Reads o.l.program n d.prop.name → Outer o n
  | call {n e f r ns} : o.l.program.nodes.val[n.val]? = some e → e.term = .Call f r →
      Bundle o.l.program r ns → (ns = [] ∨ n = o.row) →
      (∀ j ∈ f :: ns, Outer o j) → Outer o n
  | spread {n e f site} : o.l.program.nodes.val[n.val]? = some e → e.term = .Spread f site →
      Outer o f → Outer o n

private theorem outer_inner (eq : o.c = some d) {w} (h : Inner o.l.program d.prop.name n w) :
    Outer o n := by
  cases h with
  | constant at_ atom => exact .constant at_ atom
  | nested at_ form _ read row =>
    exact .call at_ form row (.inl rfl) (by simp only [List.mem_singleton,forall_eq]; exact .callee eq at_ form read)

theorem outer_root (o : Opening) : Outer o o.row := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  have scene := load.scene
  generalize eq : o.c = c at scene
  generalize o.p.worksheet = w at scene
  cases scene with
  | literal _ _ at_ atom => exact .constant at_ atom
  | call _ _ clause =>
    obtain ⟨e,get,form,_⟩ := clause.call.row
    refine .call get form clause.call.args (.inr rfl) ?_
    intro j mem
    rcases List.mem_cons.mp mem with rfl|hit
    · exact .callee eq get form clause.call.callee
    obtain ⟨_,get⟩ := List.mem_iff_getElem?.mp hit
    obtain ⟨_,_,arg⟩ := paired clause.call.each get
    cases arg with
    | plain item => exact outer_inner eq item
    | spread read kind item => exact .spread read kind (outer_inner eq item)

theorem Outer.direct (p : Outer o n) (answers : Answers s) {k} (read : Reads o.l.program n k) :
    ∃ m, Points s.f n (.Direct m) := by
  obtain ⟨e,get,form⟩ := read
  cases p with
  | callee eq at_ call spelling => exact ⟨_,answers.direct _ eq _ _ _ _ at_ call spelling⟩
  | constant at_ atom =>
    cases Option.some.inj (at_.symm.trans get)
    rw [form] at atom
    cases atom
  | call at_ kind | spread at_ kind =>
    cases Option.some.inj (at_.symm.trans get)
    cases kind.symm.trans form

theorem Outer.parts (p : Outer o n) : (n ≠ o.row → (kids o.l.program n).length ≤ 1) ∧
    ∀ j ∈ kids o.l.program n, Outer o j := by
  cases p with
  | @constant _ e _ get atom =>
    simp only [kids,get,Option.map_some]
    generalize e.term = t at atom ⊢
    cases atom <;> simp
  | callee _ _ _ read =>
    obtain ⟨_,get,form⟩ := read
    simp [kids,get,form]
  | call get form row size below =>
    rw [kids_call get form row]
    exact ⟨fun ne => by simp [size.resolve_right ne],below⟩
  | spread get form child => simp [kids,get,form,child]

theorem clause_flat (eq : o.c = some d) :
    ∃ e, o.l.program.nodes.val[d.item.val]? = some e ∧ Flat e.term := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  have scene := load.scene
  rw [eq] at scene
  generalize o.p.worksheet = w at scene
  cases scene with
  | call _ _ clause =>
    have item := clause.item
    generalize «syntax».Application.body _ = a at item
    cases item with
    | constant get atom => exact ⟨_,get,flat_atom atom⟩
    | read get form => exact ⟨_,get,by rw [form]; exact .read _⟩

theorem flat_kids {e} (get : g.nodes.val[n.val]? = some e) (flat : Flat e.term) :
    kids g n = [] := by
  simp only [kids,get,Option.map_some]
  generalize e.term = t at flat ⊢
  cases flat <;> rfl

inductive Owned (o : Opening) : Nat → graph.Node → Prop where
  | top {n : graph.Node} : Outer o n → Owned o (0#usize : Usize).val n
  | inner {d : Cast} : o.c = some d → Owned o d.prop.body.val d.item

theorem Owned.below (p : Owned o i n) : ∀ j ∈ kids o.l.program n, Owned o i j := by
  cases p with
  | top shape => exact fun _ hit => .top (shape.parts.2 _ hit)
  | inner eq =>
    obtain ⟨_,get,flat⟩ := clause_flat eq
    simp [flat_kids get flat]

theorem Owned.root (p : Owned o (0#usize : Usize).val n) : Outer o n := by
  generalize h : (0#usize : Usize).val = a at p
  cases p with
  | top shape => exact shape
  | inner eq => exact ((way o).inner _ eq).2.2.2.2.1 (UScalar.eq_of_val_eq h.symm) |>.elim

theorem Owned.item (eq : o.c = some d) (p : Owned o d.prop.body.val n) : n = d.item := by
  generalize h : d.prop.body.val = a at p
  cases p with
  | top _ => exact (((way o).inner _ eq).2.2.2.2.1 (UScalar.eq_of_val_eq h)).elim
  | inner same => cases Option.some.inj (same.symm.trans eq); rfl

open Ownership in
theorem child {e cs tag} {k : graph.Name} (p : Tame b k n) (get : b.nodes.val[n.val]? = some e)
    (order : Ownership.children b e.term = some cs) (hit : (j,tag) ∈ cs) : j ∈ kids b n := by
  cases p with
  | leaf read flat =>
    cases Option.some.inj (read.symm.trans get)
    generalize e.term = f at flat order
    cases flat <;> (cases order; cases hit)
  | call read form _ row _ =>
    cases Option.some.inj (read.symm.trans get)
    rw [kids_call get form row]
    obtain ⟨v,at_,rfl⟩ := row
    rw [form] at order
    simp only [Ownership.children,at_,Option.map_some,Option.some.injEq] at order
    subst order
    rcases List.mem_cons.mp hit with eq|rest
    · cases eq; exact List.mem_cons_self
    obtain ⟨⟨a,i⟩,mem,eq⟩ := List.mem_map.mp rest
    cases eq
    exact List.mem_cons_of_mem _ (List.fst_mem_of_mem_zipIdx mem)
  | spread read form below =>
    cases Option.some.inj (read.symm.trans get)
    rw [form] at order
    cases order
    cases List.mem_singleton.mp hit
    simp [kids,get,form]

end RustM4.Sheet.SourceSheetMoves
