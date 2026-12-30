import Proofs.M4.SourceDiscoveryImage

/-! The declaration pass only appends at written owners. An
assignment's private algorithms and a family shell are strictly
beyond them. Later declarations preserve their discovery fields. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery Lowering

structure Later (cut : Nat) (g h : graph.Graph) : Prop where
  grow : Retains g h
  fixed : ∀ (j : graph.Instance) q, cut ≤ j.val → g.bodies.val[j.val]? = some q →
    ∃ a, h.bodies.val[j.val]? = some a ∧ a.properties = q.properties ∧ SameHead q a

variable {cut : Nat} {g h z : graph.Graph}

theorem Later.refl (g : graph.Graph) (cut : Nat) : Later cut g g :=
  ⟨.refl _,fun _ _ _ get => ⟨_,get,rfl,rfl,rfl,rfl⟩⟩

theorem Later.trans (p : Later cut g h) (q : Later cut h z) : Later cut g z := by
  refine ⟨p.grow.trans q.grow,?_⟩
  intro j a high read
  obtain ⟨b,seen,first,head⟩ := p.fixed _ _ high read
  obtain ⟨c,hit,last,after⟩ := q.fixed _ _ high seen
  exact ⟨c,hit,last.trans first,after.kind.trans head.kind,after.parameters.trans head.parameters,
    after.arms.trans head.arms⟩

theorem later {owner : graph.Instance} {ms changed left}
    (post : Added g h owner ms changed left) (low : owner.val < cut)
    (below : ∀ i ∈ changed, i < cut) : Later cut g h := by
  refine ⟨post.grows,?_⟩
  intro j q high get
  have ne : j ≠ owner := by rintro rfl; omega
  have off : j.val ∉ changed := fun hit => (Nat.not_lt_of_le high) (below _ hit)
  obtain ⟨a,read,fields⟩ := post.order _ _ get
  obtain ⟨b,seen,head⟩ := post.steady _ _ get off
  have eq : b = a := Option.some.inj (seen.symm.trans read)
  subst b
  simp only [ite_eq_right ne,List.append_nil] at fields
  exact ⟨a,read,alloc.vec.Vec.ext _ _ fields,head⟩

theorem Later.projection (post : Later cut h z) (low : cut ≤ g.bodies.val.length)
    (j : graph.Instance) (q : graph.Algorithm) (fresh : g.bodies.val.length ≤ j.val)
    (seen : h.bodies.val[j.val]? = some q) :
    ∃ w, z.bodies.val[j.val]? = some w ∧ w.opens = q.opens ∧ w.output = q.output ∧
      w.properties = q.properties ∧ w.kind = q.kind := by
  obtain ⟨a,read,props,head⟩ := post.fixed _ _ (low.trans fresh) seen
  obtain ⟨b,get,retained⟩ := post.grow.bodies _ _ seen
  have eq : b = a := Option.some.inj (get.symm.trans read)
  subst b
  exact ⟨a,read,retained.opens,retained.output,props,head.kind⟩

theorem Later.family (post : Later cut h z) (low : cut ≤ g.bodies.val.length)
    (j : graph.Instance) (q : graph.Algorithm) (fresh : g.bodies.val.length ≤ j.val)
    (seen : h.bodies.val[j.val]? = some q) :
    ∃ w, z.bodies.val[j.val]? = some w ∧ w.opens = q.opens ∧ w.arms = q.arms ∧
      w.kind = q.kind := by
  obtain ⟨a,read,_,head⟩ := post.fixed _ _ (low.trans fresh) seen
  obtain ⟨b,get,retained⟩ := post.grow.bodies _ _ seen
  have eq : b = a := Option.some.inj (get.symm.trans read)
  subst b
  exact ⟨a,read,retained.opens,head.arms,head.kind⟩

theorem earlier (grow : Retains g h) {j : Job} (after : Since h j) : Since g j := by
  have count : g.nodes.val.length ≤ h.nodes.val.length := by
    by_contra outside
    have low := Nat.lt_of_not_ge outside
    have get := grow.nodes _ _ (List.getElem?_eq_getElem low)
    rw [List.getElem?_eq_none le_rfl] at get
    contradiction
  cases j with
  | body => exact grow.length.trans after
  | row | rest => exact count.trans after

def NewJobs (g h : graph.Graph) (extra : List Job) :=
  extra.Nodup ∧ ∀ j ∈ extra, Since g j ∧ ¬ Since h j

theorem NewJobs.join {xs ys} (first : NewJobs g h xs) (second : NewJobs h z ys)
    (p : Retains g h) (q : Retains h z) :
    NewJobs g z (xs ++ ys) := by
  refine ⟨List.nodup_append.mpr ⟨first.1,second.1,?_⟩,?_⟩
  · intro j a k b eq
    subst k
    exact (first.2 _ a).2 (second.2 _ b).1
  intro j mem
  rcases List.mem_append.mp mem with old | new
  · obtain ⟨low,high⟩ := first.2 _ old
    exact ⟨low,fun later => high (earlier q later)⟩
  obtain ⟨low,high⟩ := second.2 _ new
  exact ⟨earlier p low,high⟩

end RustM4.SourceAdmission.SourceBranches.Expansion
