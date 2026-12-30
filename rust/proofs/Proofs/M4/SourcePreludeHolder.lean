import Proofs.M4.SourcePreludeBranches
import Relations.M4.SourceImage

/-! A member added by the prelude names a body allocated during the same
installation. The two tables grow independently, since both Math spellings
refer to the same body. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel

namespace SourcePreludeHolder

open RustM2

private def Targets (base g : graph.Graph) : Prop :=
  base.bodies.val.length ≤ g.bodies.val.length ∧
  ∀ (m : graph.Member) p, base.members.val.length ≤ m.val →
    g.members.val[m.val]? = some p → base.bodies.val.length ≤ p.body.val

variable {base g h v : graph.Graph} {i j : graph.Instance}

private theorem Targets.names (ok : Targets base g) (names : graph.Names) :
    Targets base {g with names} := ok

private theorem Targets.slot {k} (ok : Targets base g)
    (call : graph.Graph.slot g k = .ok (i,h)) :
    Targets base h ∧ base.bodies.val.length ≤ i.val := by
  obtain ⟨index,size⟩ := Lowering.SlotCount.slot call
  refine ⟨⟨by rw [size]; exact Nat.le_succ_of_le ok.1,?_⟩,by rw [index]; exact ok.1⟩
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ok.2

private theorem Targets.edit {a back} (ok : Targets base g)
    (call : graph.Graph.edit g i = .ok (a,back)) (b : graph.Algorithm) :
    Targets base (back b) := by
  obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  exact ⟨by rw [Lowering.put_length]; exact ok.1,ok.2⟩

private theorem Targets.member {word m} (ok : Targets base g)
    (call : prelude.member g i word j = .ok (m,h))
    (fresh : base.bodies.val.length ≤ j.val) : Targets base h := by
  unfold prelude.member graph.Graph.declare at call
  obtain ⟨table,push,call⟩ := returned call
  obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
  obtain ⟨properties,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have added : Targets base {g with members := table} := by
    refine ⟨ok.1,?_⟩
    intro k p newMember hit
    change table.val[k.val]? = some p at hit
    rw [Host.pushedAny push] at hit
    by_cases earlier : k.val < g.members.val.length
    · rw [List.getElem?_append_left earlier] at hit
      exact ok.2 k p newMember hit
    rw [List.getElem?_append_right (Nat.le_of_not_gt earlier)] at hit
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hit)
    exact fresh
  exact added.edit edit {a with properties}

-- Signature storage changes the pattern table, then edits the new body.
private theorem Targets.configured {k xs params a back} (ok : Targets base g)
    (slot : graph.Graph.slot g (.Native k) = .ok (i,h))
    (list : graph.Graph.signature h xs = .ok (params,v))
    (edit : graph.Graph.edit v i = .ok (a,back)) :
    Targets base (back {a with parameters := params}) ∧ base.bodies.val.length ≤ i.val := by
  obtain ⟨made,fresh⟩ := ok.slot slot
  have saved : Targets base v := by
    unfold graph.Graph.signature at list
    obtain ⟨_,_,list⟩ := returned list
    obtain ⟨_,_,list⟩ := returned list
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective list)
    exact made
  exact ⟨saved.edit edit _,fresh⟩

private theorem Targets.signature {k a b c} (ok : Targets base g)
    (call : prelude.signature g k a b c = .ok (i,h)) :
    Targets base h ∧ base.bodies.val.length ≤ i.val := by
  unfold prelude.signature at call
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨x,_,_⟩,first,call⟩ := returned call
  have one : Targets base x := by
    cases flag
    · obtain ⟨_,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨⟨_,_⟩,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      cases Result.ok_injective first
      exact ok
    cases Result.ok_injective first
    exact ok
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨y,_⟩,second,call⟩ := returned call
  have two : Targets base y := by
    cases flag
    · obtain ⟨⟨_,_⟩,_,second⟩ := returned second
      obtain ⟨_,_,second⟩ := returned second
      obtain ⟨_,_,second⟩ := returned second
      cases Result.ok_injective second
      exact one
    cases Result.ok_injective second
    exact one
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨z,_⟩,third,call⟩ := returned call
  have three : Targets base z := by
    cases flag
    · obtain ⟨⟨_,_⟩,_,third⟩ := returned third
      obtain ⟨_,_,third⟩ := returned third
      obtain ⟨_,_,third⟩ := returned third
      cases Result.ok_injective third
      exact two
    cases Result.ok_injective third
    exact two
  obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
  obtain ⟨⟨_,_⟩,list,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact three.configured slot list edit

private theorem Targets.register {word k a b c m} (ok : Targets base g)
    (call : prelude.register g i word k a b c = .ok (m,h)) : Targets base h := by
  unfold prelude.register at call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  obtain ⟨made,fresh⟩ := (ok.names names).signature make
  exact made.member call fresh

private theorem Targets.paired {word short a b} (ok : Targets base g)
    (call : prelude.math g i j word short a b = .ok h) : Targets base h := by
  simp only [prelude.math,lift,bind_ok] at call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
  obtain ⟨⟨_,lower⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,plain,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨made,fresh⟩ := ok.signature make
  have first := (made.names names).member publish fresh
  exact (first.names lower).member plain fresh

private abbrev Advances (base g : graph.Graph) (r : Result graph.Graph) :=
  Access.Root.Returns (fun h => Targets base g → Targets base h) r

private theorem next {word k a b c} {f : graph.Member × graph.Graph → Result graph.Graph}
    (tail : ∀ m h, Advances base h (f (m,h))) :
    Advances base g (Aeneas.Std.bind (prelude.register g i word k a b c) f) := by
  intro t get ok
  obtain ⟨⟨m,u⟩,call,run⟩ := returned get
  exact tail m u _ run (ok.register call)

set_option maxHeartbeats 3400000 in
private theorem builtins (base g : graph.Graph) (owner : graph.Instance) :
    Advances base g (prelude.builtins g owner) := by
  simp only [prelude.builtins,lift,bind_ok]
  repeat
    refine next ?_
    intro _ _
  intro t get ok
  cases Result.ok_injective get
  exact ok

private theorem nextPair {word short a b} {f : graph.Graph → Result graph.Graph}
    (tail : ∀ h, Advances base h (f h)) :
    Advances base g (Aeneas.Std.bind (prelude.math g i j word short a b) f) := by
  intro t get ok
  obtain ⟨u,call,run⟩ := returned get
  exact tail u _ run (ok.paired call)

set_option maxHeartbeats 3400000 in
private theorem mathematics (base g : graph.Graph) (owner root : graph.Instance) :
    Advances base g (prelude.mathematics g owner root) := by
  simp only [prelude.mathematics,lift,bind_ok]
  repeat
    refine nextPair ?_
    intro _
  exact fun _ call ok => ok.paired call

private theorem Targets.operation {op} (ok : Targets base g)
    (call : prelude.operation g i op = .ok h) : Targets base h := by
  simp only [prelude.operation,core.slice.Slice.iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  -- The parameter loop returns only names and patterns.
  obtain ⟨⟨names,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
  obtain ⟨⟨_,_⟩,list,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨made,fresh⟩ := (ok.names names).configured slot list edit
  exact made.member publish fresh

private theorem Targets.operations {it : Iter prelude.Operation} {ops} (ok : Targets base g)
    (rest : Rest it ops) (call : prelude.install_loop it g i = .ok h) : Targets base h := by
  induction ops generalizing it g with
  | nil =>
    rw [prelude.install_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons op ops ih =>
    obtain ⟨_,read,left⟩ := RustM2.more rest
    rw [prelude.install_loop,read,bind_ok] at call
    obtain ⟨_,put,call⟩ := returned call
    exact ih (ok.operation put) left call

private theorem installed {ops p} (call : prelude.install g ops = .ok (p,h)) :
    Targets g h := by
  simp only [prelude.install,lift,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at call
  obtain ⟨⟨owner,start⟩,first,call⟩ := returned call
  obtain ⟨_,std,call⟩ := returned call
  obtain ⟨⟨_,_⟩,load,call⟩ := returned call
  obtain ⟨⟨math,_⟩,ns,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,top⟩,key,call⟩ := returned call
  obtain ⟨_,pairs,call⟩ := returned call
  obtain ⟨_,extensions,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,last⟩,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have initial : Targets g g := by
    refine ⟨le_rfl,?_⟩
    intro m p fresh hit
    rw [List.getElem?_eq_none fresh] at hit
    contradiction
  have built := builtins g start owner _ std (initial.slot first).1
  obtain ⟨made,fresh⟩ := (built.register load).slot ns
  have published := (made.names names).member key fresh
  have fixed := mathematics g top owner math _ pairs published
  exact (fixed.operations (rest_start ops) extensions).names last

end SourcePreludeHolder

theorem source_prelude_holder {g h : graph.Graph} {ops : Slice prelude.Operation} {p : prelude.Prelude}
    (call : prelude.install g ops = .ok (p,h)) :
    ∀ (m : graph.Member) (n : graph.Node), g.members.val.length ≤ m.val →
      SourceImage.Holds h n m → False := by
  intro m n fresh held
  obtain ⟨item,a,_,_,_,get,read,kind,_⟩ := held
  have bound := (SourcePreludeHolder.installed call).2 m item fresh get
  obtain ⟨_,native,_⟩ := source_prelude_branches call _ a bound read
  rw [kind] at native
  contradiction

end RustM4.SourceAdmission
