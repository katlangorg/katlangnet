import Proofs.M4.HostLedger

/-! Resolve the actual catalog lookup. A retained hit spends only the
incoming scan. If the key is still spare, removing it can pay even
for an allocation attempt before the hit flag is known. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

-- Resolve the imported expression operators to ordinary arithmetic.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul

variable {g : graph.Graph} {root q : Part} {d : Network} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {R : Regions.Store} {names : List graph.Name}
    {keys spent spare : List ContextKey} {places : List Place} {height steps : Nat}
    {v z : Validation} {k : Usize} {p path : Path} {title : Option graph.Name}
    {label : Option graph.Member} {ps : List Part} {work storage n : Nat}

variable {plan : Plan g d root s keep R names keys places height steps} {rank : Nat}

def Fresh (_ : Plan g d root s keep R names keys places height steps)
    (v : Validation) (q : Part) (ps : List Part) (n rank : Nat) :=
  ∃ spent spare, History d root v keys spent spare (destinations d q ++ ps) ∧
    n + schedule d (names.length * height) q + PendingCost g d names.length height spare ≤ rank ∧
    Pool places height steps
      (n + schedule d (names.length * height) q + PendingCost g d names.length height spare +
        armWork g q + parentWork g q)
      (PendingSpace g spare + 3 + 3 * parentWork g q) v.chains v.clock

theorem Fresh.finish (fresh : Fresh plan v q ps n rank) (same : z.regions = v.regions)
    (kept : z.visited = v.visited)
    (pay : Pays v.clock z.clock (armWork g q + parentWork g q) (3 + 3 * parentWork g q))
    (grow : Grows v.chains z.chains) :
    Ledger plan z (destinations d q ++ ps) (n + schedule d (names.length * height) q) rank := by
  obtain ⟨_,_,past,time,pool⟩ := fresh
  refine ⟨_,_,past.move same grow.slots (by rw [kept];simp),time,?_⟩
  exact pool.debit grow pay (by omega) (by omega)

theorem cut_reset {i : graph.Instance}
    (cut : Regions.Cut g (fun a => Regions.External g d a (.Body i)) path p) :
    Regions.Cut g (fun a => Regions.External g d a (.Body i)) (outside g i path) p := by
  by_cases reset : rooted g i = true
  · have no : ∀ a, ¬Regions.External g d a (.Body i) := by
      intro a use
      cases use with
      | direct relevant | childHead relevant => exact relevant reset
    cases cut.only (Regions.Cut.no_reads _ _ no)
    exact Regions.Cut.no_reads _ _ no
  simpa [outside,reset] using cut

theorem Plan.lookup (plan : Plan g d root s keep R names keys places height steps)
    (seen : Seen g keep root ⟨q,path,title⟩) (live : Live g keep R v)
    (code : Coded v.chains.slots.val k p) (included : p <:+ path)
    (reset : ∀ tail, Regions.Cut g (fun a => Regions.External g d a q) path tail →
      Regions.Cut g (fun a => Regions.External g d a q) p tail)
    (funds : Ledger plan v (q::ps) (n + names.length * height) rank) :
    ∃ b c m, admission.validation.Validation.first v s q k =
      .ok (b,{v with visited := c,clock := m}) ∧
      Live g keep R {v with visited := c,clock := m} ∧
      (b = false → Ledger plan {v with visited := c,clock := m} ps n rank) ∧
      (b = true → Fresh plan {v with visited := c,clock := m} q ps n rank) := by
  have wd := plan.world
  have active := (seen.reached wd.table wd.here).1
  have known := known_path wd.table wd.here wd.survey seen
  have reg : Regions.Storage g d root v.regions s.after.val := live.regions.symm ▸ wd.storage
  have width : Regions.Width v.regions names.length := live.regions.symm ▸ plan.width
  have eq : ∀ a, Regions.Free v.regions q a ↔ Regions.External g d a q :=
    by rw [live.regions]; exact wd.names q active
  obtain ⟨b,c,m,call,info,price⟩ := priced_first width wd.survey reg live.memo live.clean
    active eq (fun i mem => known _ (included.subset mem)) code
  obtain ⟨depth,tail,cut,key⟩ := plan.cover.frames _ seen
  have short : names.length * p.length ≤ names.length * height :=
    Nat.mul_le_mul_left _ (included.length_le.trans depth)
  obtain ⟨spent,spare,past,time,pool⟩ := funds
  obtain ⟨xs,tour⟩ := plan.tour
  have done (clean : m.failure = none) :
      Live g keep R {v with visited := c,clock := m} ∧
      (b = false → Ledger plan {v with visited := c,clock := m} ps n rank) := by
    refine ⟨live.advance info.advances clean info.visited,?_⟩
    intro hit
    obtain ⟨_,_,noted,_⟩ := info.answer clean
    refine ⟨spent,spare,past.drop.move rfl ⟨[],by simp⟩ noted.noted.kept,by omega,?_⟩
    exact pool.debit (.refl _) (price.hit hit clean) (by omega) (by omega)
  rcases charge_key past tour live.contexts active info price (reset tail cut)
      (fun small => empty_cut reg eq small (reset tail cut)) key with reuse|new
  · have clear := reuse.2.finish (pool.intact.smaller (by omega) (Nat.zero_le _))
    exact ⟨b,c,m,call,(done clear).1,(done clear).2,by simp [reuse.1]⟩
  obtain ⟨left,right,rfl,bill,jobs⟩ := new
  obtain ⟨w,a⟩ := split_key (before := left) (after := right) tail g d q names.length height
  rw [w,a] at pool
  rw [w] at time
  have clear := bill.finish (pool.intact.smaller (by omega) (by omega))
  refine ⟨b,c,m,call,(done clear).1,(done clear).2,fun yes => ⟨_,_,jobs yes,by omega,?_⟩⟩
  exact pool.debit (.refl _) bill (by omega) (by omega)

end RustM4.HostRules.Allowance
