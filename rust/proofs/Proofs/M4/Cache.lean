import Proofs.M4.Host
import Proofs.M4.Index

/-! Every token entry identifies the interned description of the same
parent handle. This proof also allows repeated visits to a shared level.
No assumption that different parents have different contents is needed. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel Ownership RustM2

structure Cached (g : graph.Graph) (t : scope.Index Usize) (d : catalog.Catalog) : Prop where
  valid : Aligned t
  catalogued : RustM3.Names.Indexed d
  stored : ∀ p id, Entry t p 0#usize id → ∃ k,
    admission.provenance.description g p = .ok k ∧ d.keys.val[id.val]? = some k

variable {g : graph.Graph} {d : catalog.Catalog} {t : scope.Index Usize}

theorem uniqueToken (encoding : Encoding g.levels.val) {p : graph.Parent} {l : graph.HostLevel}
    (get : graph.Graph.level g p = .ok l) :
    l.token = some p ∧ l.activation = none := by
  simp only [graph.Graph.level,fetch,deref_val,bind_ok] at get
  cases r : g.levels.val[p.val]? with
  | none => simp [r] at get
  | some view =>
    rw [r] at get
    cases Result.ok_injective get
    obtain ⟨⟨j,same,token⟩,activation⟩ := encoding _ _ r
    rw [eqval.mpr same] at token
    exact ⟨token,activation⟩

private theorem reserveKey (h : Cached g t d) (k : catalog.Key)
    (room : d.keys.val.length < Usize.max) :
    ∃ i added u, catalog.Catalog.intern d k = .ok ((i,added),u) ∧ Cached g t u ∧
      u.keys.val[i.val]? = some k ∧ u.keys.val.length ≤ d.keys.val.length + 1 := by
  obtain ⟨i,f,u,run,ok,seen,new⟩ := RustM3.Names.intern h.catalogued k room
  refine ⟨i,f,u,run,⟨h.valid,ok,?_⟩,seen,?_⟩
  · intro j id old
    obtain ⟨v,read,atV⟩ := h.stored j id old
    refine ⟨v,read,?_⟩
    split at new
    · rw [new.2.2,List.getElem?_append_left (List.getElem?_eq_some_iff.mp atV).choose]
      exact atV
    rw [new]
    exact atV
  split at new
  · simp [new.2.2]
  simp [new]

private theorem reused (h : Cached g t d) {k : catalog.Key} {p i v : Usize}
    (same : admission.provenance.description g p = .ok k)
    (atK : d.keys.val[i.val]? = some k) (get : Entry t p 0#usize v) :
    v = i := by
  obtain ⟨x,read,found⟩ := h.stored p v get
  cases Result.ok_injective (read.symm.trans same)
  exact eqval.mpr ((List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp found).choose
    h.catalogued.unique).mp (found.trans atK.symm))

private theorem store (h : Cached g t d) {k : catalog.Key} {p i : Usize}
    (same : admission.provenance.description g p = .ok k)
    (atK : d.keys.val[i.val]? = some k)
    (room : t.entries.val.length < Usize.max) :
    ∃ b u, scope.Index.insert t p 0#usize i = .ok (b,u) ∧
      Cached g u d ∧ u.entries.val.length ≤ t.entries.val.length + 1 := by
  obtain ⟨b,u,insert,valid,_,eq⟩ := Ownership.insert h.valid p 0#usize i room
  refine ⟨b,u,insert,⟨valid,h.catalogued,?_⟩,?_⟩
  · split at eq
    · intro j id seen
      rcases (eq.2 _ _ _).mp seen with old|⟨rfl,_,rfl⟩
      · exact h.stored _ _ old
      exact ⟨k,same,atK⟩
    rw [eq]
    exact h.stored
  split at eq
  · simp [eq.1]
  simp [eq]

def Clean (g : graph.Graph) : Prop :=
  ∀ p b, admission.provenance.invalid g p = .ok b → b = false

private theorem repeated {it ps out bad was}
    (tail : Rest it ps) (encoding : Encoding g.levels.val) (cache : Cached g t d)
    (keys : d.keys.val.length + ps.length ≤ Usize.max)
    (entries : t.entries.val.length + ps.length ≤ Usize.max)
    (run : admission.provenance.verify_loop it g t d none was = .ok (out,bad)) :
    out = none ∧ (Clean g → bad = was) := by
  induction ps generalizing it t d was with
  | nil =>
    rw [admission.provenance.verify_loop,exhausted tail,bind_ok] at run
    obtain ⟨eq,eq'⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨eq.symm,fun _ => eq'.symm⟩
  | cons p ps ih =>
    obtain ⟨j,next,rest⟩ := more tail
    simp only [List.length_cons] at keys entries
    rw [admission.provenance.verify_loop,next,bind_ok] at run
    obtain ⟨l,read,run⟩ := returned run
    rw [(uniqueToken encoding read).1] at run
    obtain ⟨b,check,run⟩ := returned run
    obtain ⟨flag,save,run⟩ := returned run
    have same : Clean g → flag = was := by
      intro clean
      rw [clean _ _ check] at save
      exact (Result.ok_injective save).symm
    obtain ⟨k,desc,run⟩ := returned run
    obtain ⟨i,_,u,write,held,found,len⟩ := reserveKey cache k (by omega)
    obtain ⟨old,get,relation⟩ := indexed held.valid p 0#usize
    simp [write,get] at run
    cases old with
    | none =>
      obtain ⟨_,v,add,fresh,size⟩ := store held desc found (by omega)
      simp [add] at run
      obtain ⟨eq,h⟩ := ih rest fresh (by omega) (by omega) run
      exact ⟨eq,fun clean => (h clean).trans (same clean)⟩
    | some v =>
      have eq := reused held desc found ((relation v).mp rfl)
      simp [eq] at run
      obtain ⟨eq,h⟩ := ih rest held (by omega) (by omega) run
      exact ⟨eq,fun clean => (h clean).trans (same clean)⟩

theorem verify_result {parents v}
    (encoding : Encoding g.levels.val) (run : admission.provenance.verify g parents = .ok v) :
    (v = none ∨ v = some .HostMisplaced) ∧ (Clean g → v = none) := by
  obtain ⟨t,create,ok,len,empty⟩ := Ownership.empty Usize
  have catalog : catalog.Catalog.new = .ok RustM3.Names.blank := by
    simp [catalog.Catalog.new,RustM3.Names.blank]
  have cache : Cached g t RustM3.Names.blank :=
    ⟨ok,RustM3.Names.empty,fun p i held => nomatch ((empty _ _ i).mpr held)⟩
  simp only [admission.provenance.verify,create,catalog,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at run
  obtain ⟨⟨result,bad⟩,steps,run⟩ := returned run
  obtain ⟨same,quiet⟩ := repeated (rest_start _) encoding cache (by simp [RustM3.Names.blank])
    (by simp [len]) steps
  cases bad with
  | false => simp [same] at run; simp [←run]
  | true =>
    have invalid : ¬Clean g := fun h => Bool.noConfusion (quiet h)
    simp at run
    simp [←run,invalid]

theorem verify_consistent {parents v}
    (encoding : Encoding g.levels.val) (run : admission.provenance.verify g parents = .ok v) :
    v = none ∨ v = some .HostMisplaced := (verify_result encoding run).1

/-! Progress given payloads. The construction of those payloads from
the structural traversal is separate, so the same cache proof applies to
both possible entry kinds. -/

def Inspectable (g : graph.Graph) (p : graph.Parent) : Prop :=
  ∃ l k b, graph.Graph.level g p = .ok l ∧
    admission.provenance.description g p = .ok k ∧ admission.provenance.invalid g p = .ok b

private theorem walk_clean {it ps}
    (tail : Rest it ps) (encoding : Encoding g.levels.val) (cache : Cached g t d)
    (keys : d.keys.val.length + ps.length ≤ Usize.max)
    (entries : t.entries.val.length + ps.length ≤ Usize.max)
    (clean : Clean g) (ready : ∀ p ∈ ps, Inspectable g p) :
    admission.provenance.verify_loop it g t d none false = .ok (none,false) := by
  induction ps generalizing it t d with
  | nil =>
    rw [admission.provenance.verify_loop,exhausted tail,bind_ok]
    rfl
  | cons p ps ih =>
    obtain ⟨j,next,rest⟩ := more tail
    simp only [List.length_cons] at keys entries
    obtain ⟨l,k,b,read,desc,test⟩ := ready p (by simp)
    have suffix : ∀ q ∈ ps, Inspectable g q := fun q mem => ready q (List.mem_cons_of_mem _ mem)
    have token := (uniqueToken encoding read).1
    have quiet := clean p b test
    obtain ⟨i,_,u,write,held,found,len⟩ := reserveKey cache k (by omega)
    obtain ⟨old,get,relation⟩ := indexed held.valid p 0#usize
    rw [admission.provenance.verify_loop,next,bind_ok]
    cases old with
    | none =>
      obtain ⟨_,v,add,fresh,size⟩ := store held desc found (by omega)
      have run := ih rest fresh (by omega) (by omega) suffix
      simp [read,token,test,quiet,desc,write,get,add,run]
    | some v =>
      have eq := reused held desc found ((relation v).mp rfl)
      have run := ih rest held (by omega) (by omega) suffix
      simp [read,token,test,quiet,desc,write,get,eq,run]

theorem verify_clean (encoding : Encoding g.levels.val) (clean : Clean g) (ps : Slice graph.Parent)
    (ready : ∀ p ∈ ps.val, Inspectable g p) :
    admission.provenance.verify g ps = .ok none := by
  obtain ⟨t,create,ok,len,empty⟩ := Ownership.empty Usize
  have catalog : catalog.Catalog.new = .ok RustM3.Names.blank := by
    simp [catalog.Catalog.new,RustM3.Names.blank]
  have cache : Cached g t RustM3.Names.blank :=
    ⟨ok,RustM3.Names.empty,fun p i held => nomatch ((empty _ _ i).mpr held)⟩
  have done := walk_clean (rest_start ps) encoding cache (by simp [RustM3.Names.blank])
    (by simp [len]) clean ready
  simp [admission.provenance.verify,create,catalog,done,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]

end RustM4.Host
