import Proofs.M4.UseSpace

/-! A projection to the unchanged lowering relation. The only
reachable clause addresses are in the raw arm table, and the
offset used by the target region cancels on both sides. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Blocks

open CoreView Lowering

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

variable {r : lower.Region}

structure Published (z : Space) : Prop where
  subset : ∀ i ∈ Registry.assigned z.tree, i ∈ Registry.allArms z.tree
  disjoint : ∀ i ∈ properties z.tree, i ∉ Registry.allArms z.tree

theorem published {t cap profile d} (read : parser.parse t cap profile = .ok d) :
    Published ⟨d.tree,xs,u⟩ := by
  obtain ⟨_,perm,part⟩ := Registry.arm_pool (Registry.records read)
  refine ⟨fun i h => part.subset (perm.mem_iff.mpr h),?_⟩
  have separate := (List.nodup_append.mp (owned read)).2.2
  exact fun _ hp ha => separate _ ha _ hp rfl

theorem Published.node (claims : Published z) (ok : z.node n) :
    FreeNode r z.tree n := by
  intro e get
  cases h : e.form <;> try trivial
  rename_i id
  rw [FreeForm,Registry.mem_touched]
  intro used
  have bare : id.val ∈ direct z.tree n := by simp [direct,get,h,block]
  exact (ok.2 _ bare).1.2 (List.mem_append_right _ (List.mem_append_left _ (claims.subset _ used)))

theorem Published.bundle (claims : Published z) (ok : z.bundle out) :
    FreeRows r z.tree out :=
  fun _ get _ mem => claims.node (Space.items ok get mem)

theorem Published.body (claims : Published z) (valid : Intact z) {id : raw.Body}
    (ok : z.body id.val) : FreeBody r z.tree id :=
  fun _ get => ⟨claims.bundle (valid.opens _ (List.mem_of_getElem? get)),
    claims.bundle (Space.output ok get)⟩

theorem Published.args (claims : Published z) {o} (ok : z.args o) :
    FreeArgs r z.tree o := by
  cases o
  · trivial
  exact claims.bundle ok

theorem Published.children (claims : Published z) (valid : Intact z) {f}
    (ok : z.children f) : FreeChildren r z.tree f := by
  cases f <;> first
  | exact True.intro
  | exact claims.node ok
  | exact claims.bundle ok
  | exact claims.body valid ok
  | exact ⟨claims.node ok.1,claims.node ok.2⟩
  | exact ⟨claims.node ok.1,claims.bundle ok.2⟩
  | exact ⟨claims.node ok.1,claims.args ok.2.1,claims.node ok.2.2⟩

theorem Intact.separate (ok : Intact z) (claims : Published z) (r) :
    SeparateUses r z.tree (some 0#usize) := by
  refine ⟨fun e h => claims.children ok (ok.children e h),
    fun v h l m => claims.node (ok.links v h l m),?_,?_,?_⟩
  · intro i eq
    cases Option.some.inj eq
    exact claims.body ok ok.root
  · intro g group arm mem
    apply claims.body ok
    apply ok.members
    exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨g,group,List.mem_map.mpr ⟨arm,mem,rfl⟩⟩)
  intro s scope d mem
  cases d <;> try trivial
  rename_i _ id _ _
  have here : id.val ∈ properties z.tree := List.mem_flatMap.mpr
    ⟨s,scope,List.mem_flatMap.mpr ⟨_,mem,.head _⟩⟩
  exact ⟨fun touch => claims.disjoint _ here (claims.subset _ (Registry.mem_touched.mp touch)),
    claims.body ok (ok.members _ (List.mem_append_right _ here))⟩

end RustM4.ParserRoom.Uses
