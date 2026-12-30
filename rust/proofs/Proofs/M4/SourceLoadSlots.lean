import Proofs.M4.ImportDispatch
import Proofs.M4.ImportFinish

/-! The pending completions account for every active resource. Entering
a file puts its completion behind the new visits. Closing it releases
the slot before deciding whether to publish a cache entry. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

namespace SourceLoadSlots

def slots (todo : List Step) : List Usize :=
  todo.filterMap fun x => match x with
    | .Visit _ _ => none
    | .Complete r _ _ => some r.target.index

def Aligned (sz : Nat) (l : Loader) (todo : List Step) : Prop :=
  l.active.val.length = sz ∧ l.cached.val.length = sz ∧
  (slots todo).Nodup ∧
  (∀ i : Usize, i ∈ slots todo ↔ l.active.val[i.val]? = some true) ∧
  (∀ i ∈ slots todo, l.cached.val[i.val]? = some none)

variable {sz : Nat} {l k : Loader} {r : Request} {u : graph.Unit}
  {todo : List Step} {prior : Usize}

private theorem visit_prefix (ctx : Context) (xs : List modules.discover.Load) (rest : List Step) :
    slots (Loading.visits ctx xs ++ rest) = slots rest := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem complete_head :
    slots (.Complete r u prior :: todo) = r.target.index :: slots todo := rfl

private theorem index_ne {i j : Usize} (ne : i ≠ j) : j.val ≠ i.val :=
  fun eq => ne (UScalar.eq_of_val_eq eq.symm)

private theorem push_frame (before : Aligned sz l todo)
    (idle : l.active.val[r.target.index.val]? = some false)
    (vacant : l.cached.val[r.target.index.val]? = some none)
    (active : k.active = RustM3.write l.active r.target.index true)
    (cached : k.cached = l.cached) (ctx : Context) (xs : List modules.discover.Load) :
    Aligned sz k (Loading.visits ctx xs ++ .Complete r u prior :: todo) := by
  obtain ⟨len,cap,distinct,marked,empty⟩ := before
  have fresh : r.target.index ∉ slots todo := by
    intro mem
    have hit := (marked _).mp mem
    rw [idle] at hit
    contradiction
  unfold Aligned
  rw [visit_prefix,complete_head,active,cached,RustM3.write_val,List.length_set]
  refine ⟨len,cap,List.nodup_cons.mpr ⟨fresh,distinct⟩,?_,?_⟩
  · intro i
    by_cases same : i = r.target.index
    · subst i
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp idle).choose]
      exact iff_of_true List.mem_cons_self rfl
    rw [List.getElem?_set_ne (index_ne same),List.mem_cons,or_iff_right same]
    exact marked i
  intro i mem
  rcases List.mem_cons.mp mem with rfl|old
  · exact vacant
  exact empty _ old

private theorem answer_slots {g h : graph.Graph} {n out : reports.Reports}
    {room : Room} {response : modules.source.Response}
    {units ids : List graph.Unit} {tasks : List Step}
    (answer : Answer l g n r room units todo response k h out ids tasks)
    (before : Aligned sz l todo)
    (idle : l.active.val[r.target.index.val]? = some false)
    (vacant : l.cached.val[r.target.index.val]? = some none) :
    Aligned sz k tasks := by
  cases answer with
  | failed | cancelled => exact before
  | source reply =>
    cases reply with
    | length | aggregate | invalid | deep => exact before
    | entered _ _ _ _ _ _ _ _ state =>
      have active := congrArg Loader.active state
      have cached := congrArg Loader.cached state
      exact push_frame before idle vacant active cached _ _

private theorem direct_slots {owner : graph.Unit} (add : Direct l k owner u)
    (before : Aligned sz l todo) : Aligned sz k todo := by
  cases add <;> exact before

private theorem pop_frame (before : Aligned sz l (.Complete r u prior :: todo)) :
    Aligned sz (cleared l r) todo ∧ r.target.index ∉ slots todo := by
  obtain ⟨len,cap,distinct,marked,empty⟩ := before
  rw [complete_head] at distinct marked empty
  obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
  have active := (marked _).mp List.mem_cons_self
  simp only [Aligned,cleared,RustM3.write_val,List.length_set]
  refine ⟨⟨len,cap,tail,?_,fun i mem => empty i (.tail _ mem)⟩,fresh⟩
  intro i
  by_cases same : i = r.target.index
  · subst i
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp active).choose]
    simp [fresh]
  rw [List.getElem?_set_ne (index_ne same)]
  simpa only [List.mem_cons,same,false_or] using marked i

private theorem publication_slots {s : modules.source.Source} {errors : Usize}
    (save : Publication l r u s errors prior k) (before : Aligned sz l todo)
    (free : r.target.index ∉ slots todo) : Aligned sz k todo := by
  cases save with
  | failed => exact before
  | saved _ _ add =>
    apply direct_slots add
    obtain ⟨len,cap,distinct,marked,empty⟩ := before
    simp only [Aligned,Imported.publish,RustM3.write_val,List.length_set]
    refine ⟨len,cap,distinct,marked,?_⟩
    intro i mem
    have ne : i ≠ r.target.index := fun eq => free (eq ▸ mem)
    rw [List.getElem?_set_ne (index_ne ne)]
    exact empty i mem

end SourceLoadSlots

open SourceLoadSlots

theorem source_initial_slots {g : graph.Graph} {cfg : Settings} {table : modules.source.Inputs}
    {l : Loader} {names : graph.Names} (built : Resources.Built g cfg table l names)
    (ctx : Context) (xs : List modules.discover.Load) :
    Aligned table.resources.val.length l (Loading.visits ctx xs) := by
  have no : slots (Loading.visits ctx xs) = [] := by
    simpa only [List.append_nil,slots,List.filterMap_nil] using visit_prefix ctx xs []
  unfold Aligned
  rw [built.active,built.cached,no]
  refine ⟨List.length_replicate,List.length_replicate,List.nodup_nil,?_,by simp⟩
  intro i
  refine iff_of_false List.not_mem_nil ?_
  intro hit
  exact Bool.false_ne_true (List.mem_replicate.mp (List.mem_of_getElem? hit)).2.symm

theorem source_fetch_slots {sz : Nat} {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
    {r : Request} {item : SourceImage.Resource}
    {units ids : List graph.Unit} {todo tasks : List Step}
    (prior : Aligned sz l todo)
    (idle : l.active.val[r.target.index.val]? = some false)
    (vacant : l.cached.val[r.target.index.val]? = some none)
    (step : Fetch l g n r item units todo k h out ids tasks) :
    Aligned sz k tasks := by
  cases step with
  | depth | count | nested => exact prior
  | request _ _ _ _ answer => exact answer_slots answer prior idle vacant

theorem source_reuse_slots {sz : Nat} {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
    {r : Request} {u : graph.Unit} {s : modules.source.Source} {id : graph.Instance}
    {todo : List Step} (prior : Aligned sz l todo) (step : Reuse l g n r u s id k h out) :
    Aligned sz k todo := by
  cases step with
  | over => exact prior
  | paid _ _ charge _ add =>
    obtain ⟨_,rfl,_⟩ := charge
    exact direct_slots add prior

theorem source_close_slots {sz : Nat} {l b k : Loader} {r : Request} {u : graph.Unit}
    {s : modules.source.Source} {errors prior : Usize} {todo : List Step}
    (before : Aligned sz l (.Complete r u prior :: todo))
    (charge : Receipt (cleared l r) b r u false)
    (save : Publication b r u s errors prior k) :
    Aligned sz k todo := by
  obtain ⟨tail,free⟩ := pop_frame before
  obtain ⟨_,rfl,_⟩ := charge
  exact publication_slots save tail free

end RustM4.SourceAdmission
