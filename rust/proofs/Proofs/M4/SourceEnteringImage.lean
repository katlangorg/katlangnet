import Proofs.M4.SourceCopyStack
import Proofs.M4.SourceGraphAccess

/-! What the copy of one expression says. Its children are the copies of the old children,
in the same order and with the same roles. Each list that it adds holds only copies. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Clauses materialization.copy
open Host.Storage (TermAddress)
open Ownership (tagged)

/-- The index of expressions sends the first one to the second. -/
abbrev Placed (c : Copies) (n m : graph.Node) := Ownership.Entry c.nodes n 0#usize m

/-- The index of bodies sends the first one to the second. -/
abbrev Housed (c : Copies) (i j : graph.Instance) := Ownership.Entry c.bodies i 0#usize j

/-- A child moves to its copy and keeps its role. -/
def Moves (c : Copies) (x y : Ownership.Address) : Prop := Placed c x.1 y.1 ∧ y.2 = x.2

variable {g h : graph.Graph} {c : Copies}

theorem node_answer {n m : graph.Node} (aligned : Ownership.Aligned c.nodes)
    (placed : ∃ k, Placed c n k) (call : Copies.node c n = .ok m) : Placed c n m := by
  obtain ⟨o,get,spec⟩ := Ownership.indexed aligned n 0#usize
  obtain ⟨k,hit⟩ := placed
  cases (spec k).mpr hit
  rw [Copies.node,get,bind_ok] at call
  cases Result.ok_injective call
  exact hit

theorem body_answer {i j : graph.Instance} (aligned : Ownership.Aligned c.bodies)
    (call : Copies.body c i = .ok j) :
    Housed c i j ∨ (¬∃ k, Housed c i k) ∧ j = i := by
  obtain ⟨o,get,spec⟩ := Ownership.indexed aligned i 0#usize
  rw [Copies.body,get,bind_ok] at call
  cases o with
  | some k =>
    cases Result.ok_injective call
    exact .inl ((spec _).mp rfl)
  | none =>
    cases Result.ok_injective call
    refine .inr ⟨?_,rfl⟩
    rintro ⟨k,hit⟩
    cases (spec k).mpr hit

theorem same_answer {t : scope.Index Usize} {i j k : Usize} (aligned : Ownership.Aligned t)
    (one : Ownership.Entry t i 0#usize j) (two : Ownership.Entry t i 0#usize k) : j = k := by
  obtain ⟨o,_,spec⟩ := Ownership.indexed aligned i 0#usize
  exact Option.some.inj (((spec j).mpr one).symm.trans ((spec k).mpr two))

theorem bundle_image {r s : graph.Rows} {us : alloc.vec.Vec graph.Node}
    (nodes : Ownership.Aligned c.nodes) (empty : Ownership.containsRows g 0#usize [])
    (room : ListRoom g r) (call : Copies.bundle c g r = .ok (s,h))
    (read : g.rows.val[r.val]? = some us) (placed : ∀ n ∈ us.val, ∃ m, Placed c n m) :
    h = {g with rows := h.rows} ∧ ∃ vs, h.rows.val[s.val]? = some vs ∧
      List.Forall₂ (Placed c) us.val vs.val ∧
      (h.rows = g.rows ∨ h.rows.val = g.rows.val ++ [vs]) := by
  obtain ⟨k,x,run,ok⟩ := source_copy_bundle nodes (fun nz => (room nz).1) (fun nz => (room nz).2)
  cases Result.ok_injective (run.symm.trans call)
  rcases ok with ⟨zero,same,rfl⟩ | ⟨_,place,shape,old,ns,get,rows,each⟩
  · subst zero
    subst same
    obtain ⟨v,at_,none⟩ := empty
    cases Option.some.inj (at_.symm.trans read)
    exact ⟨rfl,_,read,by rw [none]; exact .nil,.inl rfl⟩
  cases Option.some.inj (get.symm.trans read)
  refine ⟨shape,ns,?_,?_,.inr rows⟩
  · rw [rows,place,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  exact ((List.forall₂_and_left _ _).mpr ⟨placed,each⟩).imp fun _ _ ⟨p,run⟩ => node_answer nodes p run

private theorem chain_image {r s : graph.Chain} {us : alloc.vec.Vec graph.Link}
    (nodes : Ownership.Aligned c.nodes) (room : g.links.val.length < Usize.max)
    (call : Copies.chain c g r = .ok (s,h)) (read : g.links.val[r.val]? = some us)
    (placed : ∀ l ∈ us.val, ∃ m, Placed c l.operand m) :
    h = {g with links := h.links} ∧ ∃ vs, h.links.val[s.val]? = some vs ∧
      List.Forall₂ (fun x y : graph.Link => Placed c x.operand y.operand) us.val vs.val ∧
      h.links.val = g.links.val ++ [vs] := by
  obtain ⟨k,x,run,place,shape,ns,links,each⟩ := source_copy_chain (r := r) nodes room
  cases Result.ok_injective (run.symm.trans call)
  rw [read] at each
  refine ⟨shape,ns,?_,?_,links⟩
  · rw [links,place,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  exact ((List.forall₂_and_left _ _).mpr ⟨placed,each⟩).imp
    fun _ _ ⟨p,_,run⟩ => node_answer nodes p run

private theorem roles {us vs : List graph.Node} (p : walk.Position)
    (each : List.Forall₂ (Placed c) us vs) :
    List.Forall₂ (Moves c) (us.map (tagged p)) (vs.map (tagged p)) := by
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  exact each.imp fun _ _ hit => ⟨hit,rfl⟩

private theorem positions {us vs : List graph.Node} (each : List.Forall₂ (Placed c) us vs) :
    List.Forall₂ (Moves c) (Ownership.arguments us) (Ownership.arguments vs) := by
  unfold Ownership.arguments
  generalize 0 = k
  induction each generalizing k with
  | nil => exact .nil
  | cons hit _ ih =>
    simp only [List.zipIdx_cons,List.map_cons]
    exact .cons ⟨hit,rfl⟩ (ih _)

/-- Where the new lists of a graph come from. -/
structure Lists (c : Copies) (g h : graph.Graph) : Prop where
  shape : h = {g with rows := h.rows, links := h.links}
  rows : h.rows = g.rows ∨ ∃ v, h.rows.val = g.rows.val ++ [v] ∧ ∀ y ∈ v.val, ∃ x, Placed c x y
  links : h.links = g.links ∨ ∃ v, h.links.val = g.links.val ++ [v] ∧
    (∃ u ∈ g.links.val, v.val.length = u.val.length) ∧
    ∀ y ∈ v.val, ∃ x, Placed c x y.operand
  count : h.rows.val.length + h.links.val.length ≤ g.rows.val.length + g.links.val.length + 1

private theorem right_all {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (each : List.Forall₂ R xs ys) : ∀ y ∈ ys, ∃ x, R x y := by
  induction each with
  | nil => simp
  | cons hit _ ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨_,hit⟩
    exact ih y old

private theorem Lists.same (g : graph.Graph) : Lists c g g := ⟨rfl,.inl rfl,.inl rfl,Nat.le_succ _⟩

private theorem Lists.row {us vs : alloc.vec.Vec graph.Node} (shape : h = {g with rows := h.rows})
    (each : List.Forall₂ (Placed c) us.val vs.val)
    (added : h.rows = g.rows ∨ h.rows.val = g.rows.val ++ [vs]) : Lists c g h := by
  have links : h.links = g.links := by rw [shape]
  refine ⟨by rw [links]; exact shape,added.imp_right fun eq => ⟨vs,eq,right_all each⟩,.inl links,?_⟩
  rw [links]
  rcases added with eq | eq
  · rw [eq]
    omega
  rw [eq,List.length_append,List.length_singleton]
  omega

/-- The copy of a term: its children, its block, and the new lists. -/
structure Image (c : Copies) (h : graph.Graph) (s t : graph.Term) (es : List Ownership.Address) :
    Prop where
  kids : ∃ fs, Ownership.children h t = some fs ∧ List.Forall₂ (Moves c) es fs
  block : ∀ i, s = .Block i → ∃ j, t = .Block j ∧ Copies.body c i = .ok j
  plain : (∀ i, s ≠ .Block i) → ∀ i, t ≠ .Block i

/-- The handles in a copied term are valid. -/
def Handled (g : graph.Graph) (t : graph.Term) : Prop :=
  TermAddress g g.bodies.val.length t ∨ ∃ k, t = .Read k

theorem term_image {s t : graph.Term} {es : List Ownership.Address}
    (nodes : Ownership.Aligned c.nodes) (empty : Ownership.containsRows g 0#usize [])
    (room : TermRoom g s) (call : Copies.term c g s = .ok (t,h))
    (read : Ownership.children g s = some es) (placed : ∀ x ∈ es, ∃ m, Placed c x.1 m)
    (small : ∀ n m, Placed c n m → m.val < g.nodes.val.length)
    (blocks : ∀ i j, Copies.body c i = .ok j → i.val < g.bodies.val.length →
      j.val < g.bodies.val.length) (valid : Handled g s) :
    Image c h s t es ∧ Lists c g h ∧ Handled h t := by
  have one : ∀ {n m : graph.Node}, (∃ k, Placed c n k) → Copies.node c n = .ok m → Placed c n m :=
    fun hit run => node_answer nodes hit run
  unfold Copies.term at call
  cases s with
  | Number | Text | Boolean | Empty | Read | Parameter | Hole =>
    cases Result.ok_injective call
    cases Option.some.inj read
    exact ⟨⟨⟨[],rfl,.nil⟩,by simp,fun no => no⟩,.same g,valid⟩
  | Grace n before after =>
    obtain ⟨m,run,call⟩ := returned call
    cases Result.ok_injective call
    cases Option.some.inj read
    have hit := one (placed _ (List.mem_singleton_self _)) run
    exact ⟨⟨⟨_,rfl,.cons ⟨hit,rfl⟩ .nil⟩,by simp,by simp⟩,.same g,.inl (.grace (small _ _ hit))⟩
  | Block i =>
    obtain ⟨j,run,call⟩ := returned call
    cases Result.ok_injective call
    cases Option.some.inj read
    refine ⟨⟨⟨[],rfl,.nil⟩,fun k same => ?_,fun no => absurd rfl (no i)⟩,.same g,.inl (.ordinary ?_)⟩
    · cases same
      exact ⟨j,rfl,run⟩
    rcases valid with at_ | ⟨_,eq⟩
    · cases at_ with
      | ordinary inside => exact blocks _ _ run inside
    cases eq
  | Spread n site =>
    obtain ⟨m,run,call⟩ := returned call
    cases Result.ok_injective call
    cases Option.some.inj read
    have hit := one (placed _ (List.mem_singleton_self _)) run
    exact ⟨⟨⟨_,rfl,.cons ⟨hit,rfl⟩ .nil⟩,by simp,by simp⟩,.same g,
      .inl (.ordinary (small _ _ hit))⟩
  | Unary op n =>
    obtain ⟨m,run,call⟩ := returned call
    cases Result.ok_injective call
    cases Option.some.inj read
    have hit := one (placed _ (List.mem_singleton_self _)) run
    exact ⟨⟨⟨_,rfl,.cons ⟨hit,rfl⟩ .nil⟩,by simp,by simp⟩,.same g,
      .inl (.ordinary (small _ _ hit))⟩
  | Binary op a b =>
    obtain ⟨m,run,call⟩ := returned call
    obtain ⟨k,more,call⟩ := returned call
    cases Result.ok_injective call
    cases Option.some.inj read
    have left := one (placed _ List.mem_cons_self) run
    have right := one (placed _ (List.mem_cons_of_mem _ List.mem_cons_self)) more
    exact ⟨⟨⟨_,rfl,.cons ⟨left,rfl⟩ (.cons ⟨right,rfl⟩ .nil)⟩,by simp,by simp⟩,.same g,
      .inl (.ordinary ⟨small _ _ left,small _ _ right⟩)⟩
  | Capture r =>
    obtain ⟨⟨k,_⟩,run,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨us,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨shape,vs,get,each,added⟩ := bundle_image nodes empty room run at_ fun n mem =>
      placed _ (List.mem_map_of_mem mem)
    exact ⟨⟨⟨_,by simp only [Ownership.children,get,Option.map_some],roles _ each⟩,by simp,
      by simp⟩,.row shape each added,.inl (.ordinary (List.getElem?_eq_some_iff.mp get).choose)⟩
  | List r =>
    obtain ⟨⟨k,_⟩,run,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨us,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    obtain ⟨shape,vs,get,each,added⟩ := bundle_image nodes empty room run at_ fun n mem =>
      placed _ (List.mem_map_of_mem mem)
    exact ⟨⟨⟨_,by simp only [Ownership.children,get,Option.map_some],roles _ each⟩,by simp,
      by simp⟩,.row shape each added,.inl (.ordinary (List.getElem?_eq_some_iff.mp get).choose)⟩
  | Call n r =>
    obtain ⟨m,head,call⟩ := returned call
    obtain ⟨⟨k,_⟩,run,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨us,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    have hit := one (placed _ List.mem_cons_self) head
    obtain ⟨shape,vs,get,each,added⟩ := bundle_image nodes empty room run at_ fun n mem => by
      obtain ⟨i,low,rfl⟩ := List.getElem_of_mem mem
      refine placed (us.val[i],.inl i) (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨(us.val[i],i),List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem low),rfl⟩))
    have same : h.nodes = g.nodes := by rw [shape]
    exact ⟨⟨⟨tagged .Callee m :: Ownership.arguments vs.val,
      by simp only [Ownership.children,get,Option.map_some],
      .cons ⟨hit,rfl⟩ (positions each)⟩,by simp,by simp⟩,.row shape each added,
      .inl (.ordinary ⟨by rw [same]; exact small _ _ hit,(List.getElem?_eq_some_iff.mp get).choose⟩)⟩
  | Select n r =>
    obtain ⟨m,head,call⟩ := returned call
    obtain ⟨⟨k,_⟩,run,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨us,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    have hit := one (placed _ List.mem_cons_self) head
    obtain ⟨shape,vs,get,each,added⟩ := bundle_image nodes empty room run at_ fun n mem =>
      placed _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))
    have same : h.nodes = g.nodes := by rw [shape]
    exact ⟨⟨⟨tagged .Selected m :: vs.val.map (tagged .Selector),
      by simp only [Ownership.children,get,Option.map_some],
      .cons ⟨hit,rfl⟩ (roles _ each)⟩,by simp,by simp⟩,.row shape each added,
      .inl (.ordinary ⟨by rw [same]; exact small _ _ hit,(List.getElem?_eq_some_iff.mp get).choose⟩)⟩
  | Dot n field site arguments f =>
    obtain ⟨⟨_,_⟩,supply,call⟩ := returned call
    obtain ⟨m,head,call⟩ := returned call
    obtain ⟨k,last,call⟩ := returned call
    cases Result.ok_injective call
    have word : field.val < g.names.words.val.length := by
      rcases valid with at_ | ⟨_,eq⟩
      · cases at_ with
        | ordinary inside => exact inside.2.1
      cases eq
    cases arguments with
    | none =>
      cases Result.ok_injective supply
      cases Option.some.inj read
      have left := one (placed _ List.mem_cons_self) head
      have right := one (placed _ (List.mem_cons_of_mem _ List.mem_cons_self)) last
      exact ⟨⟨⟨_,rfl,.cons ⟨left,rfl⟩ (.cons ⟨right,rfl⟩ .nil)⟩,by simp,by simp⟩,.same g,
        .inl (.ordinary ⟨small _ _ left,word,small _ _ right,by simp⟩)⟩
    | some r =>
      obtain ⟨⟨_,_⟩,run,supply⟩ := returned supply
      cases Result.ok_injective supply
      obtain ⟨us,at_,rfl⟩ := Option.map_eq_some_iff.mp read
      have left := one (placed _ List.mem_cons_self) head
      have right := one (placed _ (List.mem_cons_of_mem _ List.mem_cons_self)) last
      obtain ⟨shape,vs,get,each,added⟩ := bundle_image nodes empty room run at_ fun n mem => by
        obtain ⟨i,low,rfl⟩ := List.getElem_of_mem mem
        refine placed (us.val[i],.inl i) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨(us.val[i],i),
            List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem low),rfl⟩)))
      have same : h.nodes = g.nodes := by rw [shape]
      have words : h.names = g.names := by rw [shape]
      exact ⟨⟨⟨tagged .Receiver m :: tagged .Fallback k :: Ownership.arguments vs.val,
        by simp only [Ownership.children,get,Option.map_some],
        .cons ⟨left,rfl⟩ (.cons ⟨right,rfl⟩ (positions each))⟩,by simp,by simp⟩,
        .row shape each added,.inl (.ordinary ⟨by rw [same]; exact small _ _ left,
          by rw [words]; exact word,by rw [same]; exact small _ _ right,
          by simpa using (List.getElem?_eq_some_iff.mp get).choose⟩)⟩
  | Comparison n r =>
    obtain ⟨m,head,call⟩ := returned call
    obtain ⟨⟨k,_⟩,run,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨us,at_,rfl⟩ := Option.map_eq_some_iff.mp read
    have hit := one (placed _ List.mem_cons_self) head
    obtain ⟨shape,vs,get,each,added⟩ := chain_image nodes room run at_ fun l mem =>
      placed (tagged .Operand l.operand) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l,mem,rfl⟩))
    have same : h.nodes = g.nodes := by rw [shape]
    have rows : h.rows = g.rows := by rw [shape]
    refine ⟨⟨⟨tagged .Operand m :: vs.val.map fun l => tagged .Operand l.operand,
      by simp only [Ownership.children,get,Option.map_some],
      .cons ⟨hit,rfl⟩ ?_⟩,by simp,by simp⟩,⟨by rw [rows]; exact shape,.inl rows,.inr ⟨vs,added,
        ⟨us,List.mem_of_getElem? at_,each.length_eq.symm⟩,fun y mem => by
          obtain ⟨x,hit⟩ := right_all each y mem
          exact ⟨x.operand,hit⟩⟩,?_⟩,
      .inl (.ordinary ⟨by rw [same]; exact small _ _ hit,(List.getElem?_eq_some_iff.mp get).choose⟩)⟩
    · rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
      exact each.imp fun _ _ hit => ⟨hit,rfl⟩
    rw [rows,added,List.length_append,List.length_singleton]
    omega

end RustM4.Configured.SourceEntering
