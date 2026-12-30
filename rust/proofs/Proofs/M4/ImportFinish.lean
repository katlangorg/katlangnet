import Proofs.M4.ImportWeight

/-! A completion always clears the active slot and splices the root.
Only a clean completion publishes a cache record and records the edge
in the parent. Recover both outcomes of the extracted completion step. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

def cleared (l : Loader) (r : Request) :=
  {l with active := RustM3.write l.active r.target.index false}

def publish (l : Loader) (r : Request) (u : graph.Unit) (s : modules.source.Source)
    (v : alloc.vec.Vec graph.Unit) (weight : Usize) :=
  {l with
    cached := RustM3.write l.cached r.target.index (some u),
    state := replace l.state u (completed s v weight)}

inductive Publication (l : Loader) (r : Request) (u : graph.Unit) (s : modules.source.Source)
    (errors prior : Usize) : Loader → Prop where
  | failed : errors ≠ prior → Publication l r u s errors prior l
  | saved {v weight k} : errors = prior → Resolved l.state u s v weight →
      Direct (publish l r u s v weight) k r.context.owner u →
      Publication l r u s errors prior k

variable {l k : Loader} {g h base : graph.Graph} {r : Request} {u : graph.Unit}
    {s : modules.source.Source} {id : graph.Instance} {price : Nat}
    {rs : List Resource} {units : List graph.Unit} {todo : List Step} {prior : Usize}

private theorem resources {errors : Usize} {b : Loader}
    (before : Discovery.Reserve price l g (.Complete r u prior :: todo))
    (stack : Stack l.work todo) (receipt : Receipt (cleared l r) b r u false)
    (change : Replacement g h r.literal.node r.literal.holder id)
    (step : Publication b r u s errors prior k) :
    Stack k.work todo ∧ Discovery.Reserve price k h todo ∧
      rank k todo < rank l (.Complete r u prior :: todo) := by
  obtain ⟨_,rfl,_⟩ := receipt
  have cap := before.graph.splice change
  have bound : todo.length + spare price l ≤ Usize.max := by
    have := before.stack
    rw [List.length_cons] at this
    omega
  have less : rank l todo < rank l (.Complete r u prior :: todo) := by simp [rank]
  cases step with
  | failed => exact ⟨stack,⟨cap,bound⟩,less⟩
  | saved _ _ add =>
    generalize r.context.owner = owner at add
    cases add <;> exact ⟨stack,⟨cap,bound⟩,less⟩

theorem complete_unit (files : Files rs l.capacity l.profile base l.state g units)
    (stack : Stack l.work todo) (before : Discovery.Reserve price l g (.Complete r u prior :: todo))
    (atUnit : Recorded l.state u s) (root : s.root = some id)
    (literal : FromLiteral rs g r.literal.node s)
    (which : ∀ m, r.literal.holder = some m ↔ Holds g r.literal.node m)
    (first : ¬∃ e ∈ l.state.splices.val, e.unit = u)
    (room : l.state.splices.val.length < Usize.max)
    (active : l.active.val[r.target.index.val]? = some true)
    (n : reports.Reports) (clean : n.errors = prior →
      l.cached.val[r.target.index.val]? = some none ∧ Unclaimed l.state u s ∧
      l.state.sources.val.length < Usize.max ∧ ChildrenReady l.state s.imports.val ∧
      ParentRoom l.state r.context.owner) :
    ∃ k h b, cache.Loader.finish l g n r u prior = .ok (k,h) ∧
      Receipt (cleared l r) b r u false ∧ Replacement g h r.literal.node r.literal.holder id ∧
      Publication b r u s n.errors prior k ∧ Files rs l.capacity l.profile base k.state h units ∧
      Stack k.work todo ∧ Discovery.Reserve price k h todo ∧
      rank k todo < rank l (.Complete r u prior :: todo) := by
  obtain ⟨b,h,write,receipt,change⟩ := SourceImage.splice (a := cleared l r)
    r false atUnit.1 atUnit.2 root (splice_site literal which) room
  have valid := files.splice (l := cleared l r) atUnit root literal which
    (iff_of_false Bool.false_ne_true first) (fun f => nomatch f) receipt change
  have act := RustM3.update l.active r.target.index
  rw [active] at act
  simp only [alloc.vec.Vec.deref_mut] at act
  unfold cleared RustM3.write at write
  by_cases same : n.errors = prior
  · obtain ⟨slot,fresh,space,ready,parent⟩ := clean same
    obtain ⟨splices,rfl,log⟩ := receipt
    let mid := {cleared l r with state := {l.state with splices}}
    have posted : Receipt (cleared l r) mid r u false := ⟨_,rfl,log⟩
    have entry : Recorded mid.state u s := atUnit
    obtain ⟨v,weight,call,closure⟩ := resolve (m := mid.state) space entry ready
    obtain ⟨back,update,save⟩ := edit entry
    have access := RustM3.update l.cached r.target.index
    rw [slot] at access
    simp only [alloc.vec.Vec.deref_mut] at access
    let next := publish mid r u s v weight
    have validParent : ParentRoom mid.state r.context.owner := by
      rcases parent with top|⟨t,record,count⟩
      · exact .inl top
      exact .inr ⟨t,record,count⟩
    have unclaimed : Unclaimed mid.state u s := fun j t get => fresh j t get
    have more : ParentRoom next.state r.context.owner :=
      validParent.completed_entry v weight entry
    obtain ⟨k,link,add⟩ := append_direct more u
    have good : Files rs l.capacity l.profile base next.state h units :=
      Files.completed_entry v weight (m := mid.state) valid entry unclaimed
    have effect : Publication mid r u s n.errors prior k := .saved same closure add
    refine ⟨k,h,mid,?_,posted,change,effect,good.direct add,
      resources before stack posted change effect⟩
    simp only [mid] at call update
    simp only [cache.Loader.finish,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,act,write,same,
      bne_self_eq_false,Bool.false_eq_true,ite_false,cleared,call,update,save,access]
    erw [link,bind_ok]
  have effect : Publication b r u s n.errors prior b := .failed same
  refine ⟨b,h,b,?_,receipt,change,effect,valid,resources before stack receipt change effect⟩
  simp only [cache.Loader.finish,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,act,write,
    bne_iff_ne.mpr same,ite_true]

end RustM4.SourceImage.Imported
