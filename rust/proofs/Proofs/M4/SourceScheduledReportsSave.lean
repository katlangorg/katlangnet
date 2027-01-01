import Proofs.M4.SourceScheduledReportsWalk
import Proofs.M4.RegionRecord
import Proofs.M4.Differences
import Proofs.M4.SourceCopyVisit
import Proofs.M4.SourceJoinComparison
import Proofs.M4.SourceScheduledChecksReads

/-! The comparison dictionary over one finished walk. Every part comes
after its children, so its key finds all labels that it needs. A part adds
at most two labels and a waiting body one more class. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2 Structural Written Written.Keys
open SourceScheduledSettlement (returns finishes via index_runs)
open SourceScheduledChecks ParentGraph Admit.Walk
open Clauses (empty_access)
open Clauses.CopyKeys (Ready Filled)

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g : graph.Graph} {r : Network} {s : admission.written.Shapes} {n : Nat}

private theorem tag_runs (k : catalog.Key) (id value : Usize)
    (room : k.symbols.val.length + 2 ≤ Usize.max) :
    admission.written.tag k id value ⦃ x => x.symbols.val.length = k.symbols.val.length + 2 ⦄ := by
  unfold admission.written.tag
  obtain ⟨v,one,left⟩ := RustM2.push k.symbols id (by omega)
  obtain ⟨w,two,right⟩ := RustM2.push v value (by rw [left]; simp; omega)
  rw [one,bind_ok,two,bind_ok]
  exact returns rfl (by simp [right,left])

/-- A key of one body from the labels of its parts. -/
theorem form_runs {i : graph.Instance} {a : graph.Algorithm} {ms}
    (ok : Catalogued s) (body : g.bodies.val[i.val]? = some a)
    (ready : Ready g s (bodyEdges a ms true)) (own : AvailablePart g s (.Body i))
    (room : s.classes.keys.val.length < Usize.max) :
    admission.written.Shapes.form s g i ⦃ q => Catalogued q.2 ∧ q.2.table = s.table ∧
      q.2.classes.keys.val.length ≤ s.classes.keys.val.length + 1 ⦄ := by
  have cap : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  have found := (Admit.body_iff ..).mpr body
  have part : ∀ e ∈ contents a ms, e ∈ bodyEdges a ms true := by
    intro e hit
    simp only [bodyEdges,↓reduceIte]
    exact List.mem_append_left _ hit
  have opens : Known s 1#usize a.opens :=
    ready (bare (.Rows a.opens false)) (part _ List.mem_cons_self)
  have inner : ∀ e ∈ payload a, e ∈ bodyEdges a ms true := fun e hit =>
    part e (List.mem_cons_of_mem _ (List.mem_append_right _ hit))
  obtain ⟨⟨l,first⟩,wide⟩ := own
  obtain ⟨o,second⟩ := opens
  obtain ⟨v,one,left⟩ := RustM2.push (blank.symbols) l (by simp [blank]; omega)
  obtain ⟨w,two,right⟩ := RustM2.push v o (by rw [left]; simp [blank]; omega)
  have size : w.val.length = 2 := by simp [right,left,blank]
  unfold admission.written.Shapes.form
  rw [found,bind_ok,newKey,bind_ok,_root_.RustM4.Written.declared ok.addresses first,bind_ok]
  rw [one,bind_ok,_root_.RustM4.Written.rows ok.addresses second,bind_ok,two,bind_ok]
  refine via (fun _ => True) ?_ fun key _ => ?_
  · have plain (list : payload a = [bare (.Rows a.output false),bare (.Patterns a.parameters)]) :
        (do
          let i2 ← admission.written.Shapes.list s a.parameters
          let key2 ← admission.written.tag { blank with symbols := w } 2#usize i2
          let i3 ← admission.written.Shapes.rows s a.output
          let v2 ← alloc.vec.Vec.push key2.symbols i3
          Result.ok ({ key2 with symbols := v2 } : catalog.Key)) ⦃ _ => True ⦄ := by
      obtain ⟨x,params⟩ : Known s 2#usize a.parameters :=
        ready (bare (.Patterns a.parameters)) (inner _ (by simp [list]))
      obtain ⟨y,output⟩ : Known s 1#usize a.output :=
        ready (bare (.Rows a.output false)) (inner _ (by simp [list]))
      rw [_root_.RustM4.Written.parameters ok.addresses params,bind_ok]
      go tag_runs {blank with symbols := w} 2#usize x (by simp [size]; omega) as k wider
      rw [_root_.RustM4.Written.rows ok.addresses output,bind_ok]
      obtain ⟨z,last,_⟩ := RustM2.push k.symbols y (by simp only [size] at wider; omega)
      rw [last,bind_ok]
      exact returns rfl trivial
    cases kind : a.kind with
    | Family =>
      obtain ⟨x,branches⟩ := wide a body kind
      dsimp only
      rw [_root_.RustM4.Written.branches ok.addresses branches,bind_ok]
      obtain ⟨k,run,_⟩ := finishes (tag_runs {blank with symbols := w} 1#usize x (by simp [size]; omega))
      exact returns run trivial
    | Alias target ref unused =>
      obtain ⟨x,label⟩ : Known s 0#usize target :=
        ready (rowEdge target) (inner _ (by simp [payload,kind]))
      dsimp only
      obtain ⟨v1,p1,s1⟩ := RustM2.push w 0#usize (by omega)
      have l1 : v1.val.length = 3 := by simp [s1,size]
      obtain ⟨v2,p2,s2⟩ := RustM2.push v1 x (by omega)
      have l2 : v2.val.length = 4 := by simp [s2,l1]
      obtain ⟨v3,p3,_⟩ := RustM2.push v2 1#usize (by omega)
      obtain ⟨v4,p4,_⟩ := RustM2.push v2 0#usize (by omega)
      rw [p1,bind_ok,_root_.RustM4.Written.node ok.addresses label,bind_ok,p2,bind_ok]
      split
      · rw [p3,bind_ok]
        exact returns rfl trivial
      rw [p4,bind_ok]
      exact returns rfl trivial
    | _ => exact plain (by simp [payload,kind])
  obtain ⟨x,flag,d,write,valid,_,change⟩ := RustM3.Names.intern ok.listed key room
  rw [write,bind_ok]
  refine returns rfl ⟨⟨valid,ok.addresses⟩,rfl,?_⟩
  change d.keys.val.length ≤ _
  split at change
  · simp [change.2.2]
  simp [change]

/-- The dictionary starts again with an empty table of labels. -/
theorem restart_runs (listed : RustM3.Names.Indexed s.classes) :
    admission.written.Shapes.restart s ⦃ t => Catalogued t ∧ t.classes = s.classes ∧
      t.table.entries.val.length = 0 ⦄ := by
  obtain ⟨i,new,ok,size,_⟩ := Ownership.empty Usize
  unfold admission.written.Shapes.restart
  rw [new,bind_ok]
  exact returns rfl ⟨⟨listed,ok⟩,rfl,by simp [size]⟩

/-- A table with at most `n` entries. -/
def Small {α : Type} (t : scope.Index α) (n : Nat) : Prop :=
  Aligned t ∧ t.entries.val.length ≤ n

theorem Small.add {α : Type} {t : scope.Index α} {k : Nat} (h : Small t k) (room : k < Usize.max)
    (i j : Usize) (x : α) : scope.Index.insert t i j x ⦃ q => Small q.2 (k+1) ⦄ := by
  obtain ⟨ok,size⟩ := h
  obtain ⟨b,u,put,good,_,grown⟩ := Ownership.insert ok i j x (by omega)
  refine returns put ⟨good,?_⟩
  change u.entries.val.length ≤ _
  split at grown
  · rw [grown.1,List.length_append,List.length_singleton]
    omega
  rw [grown]
  omega

/-- The labels of all parts in `xs` are known. -/
def Labelled (g : graph.Graph) (s : admission.written.Shapes) (xs : List Part) : Prop :=
  ∀ q ∈ xs, AvailablePart g s q

theorem Labelled.ready (known : Labelled g s xs) (plan : Whole g r) {p} (here : p ∈ r.nodes)
    (order : ∀ e ∈ r.children p, e.part ∈ xs) : Ready g s (r.children p) := by
  intro e hit
  have old := known _ (order e hit)
  have next := plan.arcs _ (plan.closed p here e hit)
  obtain ⟨q,site⟩ := e
  cases q with
  | Body i =>
    dsimp only at next ⊢
    generalize r.children (.Body i) = es at next
    cases next with
    | @body _ a _ read => exact ⟨a,read⟩
  | _ => exact old

private theorem saves (plan : Whole g r) (bounds : Room g empty_access) {ps : List Part} :
    ∀ {it s i k t xs}, Rest it ps → Finishes r (xs ++ ps) → xs ++ ps ⊆ r.nodes →
      Catalogued s → Limit s (3 * ps.length + n) → Labelled g s xs → Small i k →
      k + ps.length ≤ Usize.max → Aligned t →
        admission.history.History.retain_loop it s i g t
          ⦃ z => Catalogued z.1 ∧ Limit z.1 n ∧ Small z.2 (k + ps.length) ⦄ := by
  induction ps with
  | nil =>
    intro it s i k t xs rest _ _ ok room _ small _ _
    rw [admission.history.History.retain_loop,exhausted rest,bind_ok]
    exact returns rfl ⟨ok,smaller room (by omega),small⟩
  | cons p ps ih =>
    intro it s i k t xs rest order inside ok room known small width few
    obtain ⟨next,get,tail⟩ := RustM2.more rest
    have here : p ∈ r.nodes := inside (List.mem_append_right _ List.mem_cons_self)
    have before := HostRules.Regions.next_part order
    have ready := known.ready plan here before
    simp only [List.length_cons] at room width
    obtain ⟨u,run,good,space,keep,label⟩ := Clauses.CopyKeys.visit (n := 3 * ps.length + n + 1)
      (plan.arcs p here) ok bounds (smaller room (by omega)) ready
    have order' : Finishes r ((xs ++ [p]) ++ ps) := by simpa using order
    have inside' : (xs ++ [p]) ++ ps ⊆ r.nodes := by simpa using inside
    have more : ∀ v : admission.written.Shapes, v.table = u.table → Labelled g v (xs ++ [p]) := by
      intro v same q hit
      have moved : ∀ q, AvailablePart g u q → AvailablePart g v q := by
        intro q old
        have : Includes u v := by
          intro a b x entry
          unfold Class at entry ⊢
          rwa [same]
        exact this.part old
      rcases List.mem_append.mp hit with old | new
      · exact moved q (keep.part (known q old))
      cases List.mem_singleton.mp new
      exact moved p label
    rw [admission.history.History.retain_loop,get,bind_ok]
    simp only [uncurry_apply_pair,lift,bind_ok]
    rw [run,bind_ok]
    have onward : ∀ {v j}, Catalogued v → v.table = u.table → Limit v (3 * ps.length + n) →
        Small j (k+1) → admission.history.History.retain_loop next v j g t
          ⦃ z => Catalogued z.1 ∧ Limit z.1 n ∧ Small z.2 (k + (ps.length + 1)) ⦄ := by
      intro v j fine same large short
      obtain ⟨z,done,one,two,three⟩ := finishes
        (ih tail order' inside' fine large (more v same) short (by omega) few)
      refine returns done ⟨one,two,?_⟩
      rwa [show k + (ps.length + 1) = k + 1 + ps.length by omega]
    have plain := onward good rfl (smaller space (by omega)) ⟨small.1,small.2.trans (Nat.le_succ _)⟩
    cases p with
    | Body j =>
      dsimp only
      go index_runs few _ _ as o _
      split
      · have arcs := plan.arcs _ here
        have ready' : Ready g u (r.children (.Body j)) := by
          intro e hit
          have old := ready e hit
          revert old
          cases e.part with
          | Body => exact id
          | _ => exact fun old => keep.part old
        generalize r.children (.Body j) = es at arcs ready'
        cases arcs with
        | body read =>
          go form_runs good read ready' label (by have := space.catalog; omega) as ⟨f,v⟩ ⟨fine,same,grown⟩
          dsimp only at fine same grown
          simp only [uncurry_apply_pair]
          go small.add (by omega) j 0#usize f as ⟨_,w⟩ short
          exact onward fine same ⟨by have := space.catalog; omega,by
            rw [same]; have := space.table; omega⟩ short
      exact plain
    | _ => exact plain

/-- What a history knows after the walk, with room for `n` more classes. -/
structure Kept (h : admission.history.History) (n : Nat) : Prop where
  exact : Catalogued h.exact
  room : h.exact.classes.keys.val.length + n ≤ Usize.max
  original : Aligned h.original
  unloaded : Aligned h.unloaded

theorem saved_history (plan : Whole g r) (bounds : Room g empty_access) {xs : List Part} {it s i t}
    (rest : Rest it xs) (order : Finishes r xs) (inside : xs ⊆ r.nodes) (ok : Catalogued s)
    (room : Limit s (3 * xs.length + n)) (small : Small i 0) (few : Aligned t) :
    admission.history.History.retain_loop it s i g t
      ⦃ z => Catalogued z.1 ∧ Limit z.1 n ∧ Small z.2 xs.length ⦄ := by
  have width : 0 + xs.length ≤ Usize.max := by
    have := room.catalog
    omega
  obtain ⟨z,run,one,two,three⟩ := finishes (saves plan bounds (xs := []) rest order inside ok room
    (by intro q hit; simp at hit) small width few)
  exact returns run ⟨one,two,by simpa using three⟩

end RustM4.Configured.SourceScheduledReports
