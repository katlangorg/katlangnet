import Proofs.M4.SourceWrittenSurveyForest

/-! A copy can be used in any extension with the same origins. A retained
node pays for itself and for copies of its parts. Dropping Grace only
removes a visit. A lowered dot pays separately for the inserted spread. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel Ownership
open SourceSettling (Grows)
open SourceLocating (Origins before)
open Context (Must Visit)

variable {b g h : graph.Graph} {d : Forest b} {m u : overlay.Map} {n o z : graph.Node}
  {e a : graph.Expression} {es ds : List Address} {c : Context}

def Copy (d : Forest b) (m : overlay.Map) (g : graph.Graph) (n o : graph.Node) : Prop :=
  d.Here n → ∀ c : Context, c.aside = d.aside → Origins m c.map → Grows g c.graph →
    c.Visit o (d.Side n) (d.cost c.key n)

theorem Copy.later (ok : Copy d m g n o) (kept : Origins m u) (grow : Grows g h) :
    Copy d u h n o := by
  intro here c same lasts more
  refine ok here c same ?_ (grow.trans more)
  intro i p read
  obtain ⟨q,now,one⟩ := kept i p read
  obtain ⟨r,last,two⟩ := lasts i q now
  exact ⟨r,last,two.trans one⟩

private theorem parts {A : Prop} (same : c.aside = d.aside) (kept : Origins m c.map)
    (grow : Grows g c.graph) (pairs : List.Forall₂ (fun x y : Address =>
      Copy d m g x.1 y.1 ∧ x.2 = y.2) es ds)
    (inside : ∀ x ∈ es, d.Here x.1)
    (force : ∀ x ∈ es, d.Side x.1 → Must A x) :
    c.Parts A ds (es.map fun x => d.cost c.key x.1) := by
  induction pairs with
  | nil => exact .nil
  | @cons x y _ _ h _ ih =>
    refine .cons (Visit.weaken (h.1 (inside _ List.mem_cons_self) c same kept grow) ?_ le_rfl)
      (ih (fun _ mem => inside _ (List.mem_cons_of_mem _ mem))
          (fun _ mem => force _ (List.mem_cons_of_mem _ mem)))
    simpa only [Must,h.2] using force x List.mem_cons_self

theorem Copy.node (read : b.nodes.val[n.val]? = some e) (edges : children b e.term = some es)
    (tag : Ticket m o (n,false)) (hit : g.nodes.val[o.val]? = some a)
    (list : children g a.term = some ds)
    (pairs : List.Forall₂ (fun x y : Address => Copy d m g x.1 y.1 ∧ x.2 = y.2) es ds) :
    Copy d m g n o := by
  intro here c same kept grow
  have fund := d.pay here read edges c.key
  refine Context.node (before grow.nodes hit) (grow.parts list)
    (parts same kept grow pairs (d.parts here read edges)
      fun x mem => (d.shape read edges x mem).1)
    (tag.later kept) (by rw [same]; exact id) fund.1 ?_
  intro eq free
  rw [same] at free
  exact fund.2 (congrArg Prod.fst eq) free

theorem Copy.grace {l r} (read : b.nodes.val[n.val]? = some e)
    (form : e.term = .Grace z l r) (inner : Copy d m g z o) : Copy d m g n o := by
  intro here c same kept grow
  have edges : children b e.term = some [tagged .Grace z] := by rw [form]; rfl
  have side := (d.shape read edges _ List.mem_cons_self).1
  apply Visit.weaken (inner (d.parts here read edges _ List.mem_cons_self) c same kept grow)
  · simpa [Must,tagged] using side
  simpa [tagged] using (d.pay here read edges c.key).1

private theorem argument_parts {A : Prop} {xs ys : List graph.Node}
    (same : c.aside = d.aside) (kept : Origins m c.map) (grow : Grows g c.graph)
    (pairs : List.Forall₂ (Copy d m g) xs ys)
    (inside : ∀ x ∈ xs, d.Here x ∧ ¬d.Side x) (j : Nat) :
    c.Parts A ((ys.zipIdx j).map fun x => (x.1,.inl x.2)) (xs.map (d.cost c.key)) := by
  induction pairs generalizing j with
  | nil => exact .nil
  | cons h _ ih =>
    have here := inside _ List.mem_cons_self
    exact .cons (Visit.weaken (h here.1 c same kept grow) (fun a => (here.2 a).elim) le_rfl)
      (ih (fun _ mem => inside _ (List.mem_cons_of_mem _ mem)) (j+1))

theorem Copy.lower {recv fall callee receiver word site rows r xs ys v s}
    (read : b.nodes.val[n.val]? = some e) (form : e.term = .Dot recv word site rows fall)
    (edges : children b e.term =
      some (tagged .Receiver recv :: tagged .Fallback fall :: arguments xs))
    (tag : Ticket m o (n,false)) (hit : g.nodes.val[o.val]? = some a)
    (call : a.term = .Call callee r) (row : g.rows.val[r.val]? = some v)
    (value : v.val = z :: ys)
    (extra : Ticket m z (n,true)) (put : g.nodes.val[z.val]? = some s)
    (spread : s.term = .Spread receiver none)
    (first : Copy d m g fall callee) (second : Copy d m g recv receiver)
    (pairs : List.Forall₂ (Copy d m g) xs ys) : Copy d m g n o := by
  intro here c same kept grow
  let k := c.key
  have bnd := d.pay here read edges k
  have direct := d.safe.nodes _ _ read
  rw [form] at direct
  have no : ¬d.Side n := direct.1
  have primary : ¬d.Side recv := direct.2.1.2
  have inside := d.parts here read edges
  have head := inside _ List.mem_cons_self
  have back := inside _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have tail : ∀ x ∈ xs, d.Here x ∧ ¬d.Side x := by
    intro x mem
    rw [←SourceChoosing.arguments_fst xs] at mem
    obtain ⟨a,item,rfl⟩ := List.mem_map.mp mem
    have seen := List.mem_cons_of_mem (tagged .Receiver recv)
      (List.mem_cons_of_mem (tagged .Fallback fall) item)
    refine ⟨inside _ seen,fun bad => ?_⟩
    have force := (d.shape read edges _ seen).1 bad
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp item
    simp [Must] at force
  have args : (arguments xs).map (fun x => d.cost k x.1) = xs.map (d.cost k) := by
    exact (List.map_map (f := Prod.fst) (g := d.cost k) (l := arguments xs)).symm.trans
      (congrArg (List.map (d.cost k)) (SourceChoosing.arguments_fst xs))
  simp only [List.map_cons,List.sum_cons,tagged,args] at bnd
  let delta := if k = (n,true) then 1 else 0
  have cost : d.cost k fall + (delta + d.cost k recv + (xs.map (d.cost k)).sum) ≤ d.cost k n := by
    unfold delta
    split
    · next eq => have := bnd.2 (congrArg Prod.fst eq) no; omega
    · omega
  have childrenOf : children c.graph a.term =
      some (tagged .Callee callee :: arguments (z::ys)) := by
    rw [call]
    exact Option.map_eq_some_iff.mpr ⟨v,before grow.rows row,by rw [value]⟩
  have line : children c.graph s.term = some [tagged .Expanded receiver] := by rw [spread]; rfl
  have middle : c.Visit z (Must (d.Side n) (z,.inl 0)) (delta + d.cost k recv) := by
    refine Context.node (before grow.nodes put) line (ws := [d.cost k recv])
      (.cons (Visit.weaken (second head c same kept grow) (fun a => (primary a).elim) le_rfl) .nil)
      (extra.later kept) (fun h => (no (by rw [same] at h; exact h)).elim) (by simp) ?_
    intro eq _
    change k = _ at eq
    simp [delta,eq]
  refine Context.node (before grow.nodes hit) childrenOf
    (ws := d.cost k fall :: (delta + d.cost k recv) :: xs.map (d.cost k))
    (.cons (Visit.weaken (first back c same kept grow) (fun _ => .inl rfl) le_rfl)
      (.cons middle (argument_parts same kept grow pairs tail 1)))
    (tag.later kept) (by rw [same]; exact id) (by simpa using cost) ?_
  intro eq _
  change k = _ at eq
  have small : delta = 0 := by simp [delta,eq]
  have := bnd.2 (congrArg Prod.fst eq) no
  simp only [List.sum_cons]
  change _ ≤ d.cost k n
  omega

end RustM4.Configured.SourceWrittenSurvey
