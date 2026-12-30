import Proofs.M4.ListedMembers
import Proofs.M4.SlotCount

/-! Prelude installation appends nonpending natives. Track the two fields
at every body address, including slots with no corresponding member. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel

namespace SourcePreludeBranches

open RustM2

private def tag (b : graph.Algorithm) := (b.kind,b.pending)

private def nativeTag (k : graph.Contract) := (graph.Definition.Native k,false)

private def Added (g h : graph.Graph) : Prop :=
  ∃ ks : List graph.Contract, h.bodies.val.map tag = g.bodies.val.map tag ++ ks.map nativeTag

variable {g h v : graph.Graph} {i j : graph.Instance}

private theorem Added.same (eq : h.bodies = g.bodies) : Added g h :=
  ⟨[],by simp [eq]⟩

private theorem Added.names (g : graph.Graph) (n : graph.Names) :
    Added g {g with names := n} := .same rfl

private theorem Added.trans (left : Added g h) (right : Added h v) : Added g v := by
  obtain ⟨xs,first⟩ := left
  obtain ⟨ys,second⟩ := right
  exact ⟨xs ++ ys,by rw [second,first,List.append_assoc,List.map_append]⟩

private theorem slot {k} (call : graph.Graph.slot g (.Native k) = .ok (i,h)) :
    Added g h := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨[k],by simp [Host.pushedAny push,tag,nativeTag]⟩

-- Use the actual record read at the edited address, even for an arbitrary owner.
private theorem written {a back} (edit : graph.Graph.edit g i = .ok (a,back))
    (b : graph.Algorithm) (same : tag b = tag a) : Added g (back b) := by
  obtain ⟨found,rfl⟩ := SourceImage.PropertyOwners.slotOf edit
  obtain ⟨lt,read⟩ := List.getElem?_eq_some_iff.mp found
  refine ⟨[],?_⟩
  simp only [Lowering.put,RustM3.write_val,List.map_set,same,← read,List.map_nil,List.append_nil]
  have bound : i.val < (g.bodies.val.map tag).length := by simpa using lt
  rw [← List.getElem_map tag (h := bound),List.set_getElem_self]

private theorem member {word m} (call : prelude.member g i word j = .ok (m,h)) :
    Added g h := by
  unfold prelude.member graph.Graph.declare at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
  obtain ⟨properties,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact written edit {a with properties} rfl

-- Both a fixed signature and a host operation finish their parameter list
-- before allocating a body, storing the list and writing its address.
private theorem configured {k xs params a back}
    (fresh : graph.Graph.slot g (.Native k) = .ok (i,h))
    (list : graph.Graph.signature h xs = .ok (params,v))
    (edit : graph.Graph.edit v i = .ok (a,back)) :
    Added g (back {a with parameters := params}) := by
  have saved := (slot fresh).trans (.same (Lowering.SlotCount.signature list))
  exact saved.trans (written edit {a with parameters := params} rfl)

private theorem signature {k a b c} (call : prelude.signature g k a b c = .ok (i,h)) :
    Added g h := by
  unfold prelude.signature at call
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨x,_,_⟩,first,call⟩ := returned call
  have one : x.bodies = g.bodies := by
    cases flag
    · obtain ⟨_,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨⟨_,_⟩,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      obtain ⟨_,_,first⟩ := returned first
      cases Result.ok_injective first
      rfl
    cases Result.ok_injective first
    rfl
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨y,_⟩,second,call⟩ := returned call
  have two : y.bodies = x.bodies := by
    cases flag
    · obtain ⟨⟨_,_⟩,_,second⟩ := returned second
      obtain ⟨_,_,second⟩ := returned second
      obtain ⟨_,_,second⟩ := returned second
      cases Result.ok_injective second
      rfl
    cases Result.ok_injective second
    rfl
  obtain ⟨flag,_,call⟩ := returned call
  obtain ⟨⟨z,_⟩,third,call⟩ := returned call
  have three : z.bodies = y.bodies := by
    cases flag
    · obtain ⟨⟨_,_⟩,_,third⟩ := returned third
      obtain ⟨_,_,third⟩ := returned third
      obtain ⟨_,_,third⟩ := returned third
      cases Result.ok_injective third
      rfl
    cases Result.ok_injective third
    rfl
  obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
  obtain ⟨⟨_,_⟩,list,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have before : Added g z := .same (three.trans (two.trans one))
  exact before.trans (configured fresh list edit)

private theorem register {word k a b c m}
    (call : prelude.register g i word k a b c = .ok (m,h)) : Added g h := by
  unfold prelude.register at call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  exact ((Added.names g names).trans (signature make)).trans (member call)

private theorem paired {word short a b}
    (call : prelude.math g i j word short a b = .ok h) : Added g h := by
  simp only [prelude.math,lift,bind_ok] at call
  obtain ⟨⟨_,x⟩,make,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,y⟩,publish,call⟩ := returned call
  obtain ⟨⟨_,lower⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,plain,call⟩ := returned call
  cases Result.ok_injective call
  have first := ((signature make).trans (.names x names)).trans (member publish)
  exact (first.trans (.names y lower)).trans (member plain)

private abbrev Advances (g : graph.Graph) (r : Result graph.Graph) :=
  Access.Root.Returns (Added g) r

private theorem next {word k a b c} {f : graph.Member × graph.Graph → Result graph.Graph}
    (tail : ∀ m h, Advances h (f (m,h))) :
    Advances g (Aeneas.Std.bind (prelude.register g i word k a b c) f) := by
  intro t get
  obtain ⟨⟨m,u⟩,call,run⟩ := returned get
  exact (register call).trans (tail m u _ run)

set_option maxHeartbeats 3400000 in
private theorem builtins (g : graph.Graph) (owner : graph.Instance) :
    Advances g (prelude.builtins g owner) := by
  simp only [prelude.builtins,lift,bind_ok]
  repeat
    refine next ?_
    intro _ _
  intro t get
  cases Result.ok_injective get
  exact .same rfl

private theorem nextPair {word short a b} {f : graph.Graph → Result graph.Graph}
    (tail : ∀ h, Advances h (f h)) :
    Advances g (Aeneas.Std.bind (prelude.math g i j word short a b) f) := by
  intro t get
  obtain ⟨u,call,run⟩ := returned get
  exact (paired call).trans (tail u _ run)

set_option maxHeartbeats 3400000 in
private theorem mathematics (g : graph.Graph) (owner root : graph.Instance) :
    Advances g (prelude.mathematics g owner root) := by
  simp only [prelude.mathematics,lift,bind_ok]
  repeat
    refine nextPair ?_
    intro _
  exact fun _ call => paired call

private theorem operation {op} (call : prelude.operation g i op = .ok h) : Added g h := by
  simp only [prelude.operation,core.slice.Slice.iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  -- The argument loop returns just the names and patterns.
  obtain ⟨⟨names,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
  obtain ⟨⟨_,_⟩,list,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
  cases Result.ok_injective call
  exact ((Added.names g names).trans (configured fresh list edit)).trans (member publish)

private theorem operations {it : Iter prelude.Operation} {ops}
    (rest : Rest it ops) (call : prelude.install_loop it g i = .ok h) : Added g h := by
  induction ops generalizing it g with
  | nil =>
    rw [prelude.install_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .same rfl
  | cons op ops ih =>
    obtain ⟨_,read,left⟩ := RustM2.more rest
    rw [prelude.install_loop,read,bind_ok] at call
    obtain ⟨_,put,call⟩ := returned call
    exact (operation put).trans (ih left call)

private theorem installed {ops p} (call : prelude.install g ops = .ok (p,h)) :
    Added g h := by
  simp only [prelude.install,lift,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at call
  obtain ⟨⟨owner,base⟩,first,call⟩ := returned call
  obtain ⟨_,std,call⟩ := returned call
  obtain ⟨⟨_,_⟩,load,call⟩ := returned call
  obtain ⟨⟨math,space⟩,ns,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,top⟩,key,call⟩ := returned call
  obtain ⟨_,pairs,call⟩ := returned call
  obtain ⟨extra,extensions,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,last⟩,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have built := ((slot first).trans (builtins base owner _ std)).trans (register load)
  have published := ((built.trans (slot ns)).trans (.names space names)).trans (member key)
  have fixed := published.trans (mathematics top owner math _ pairs)
  have all := fixed.trans (operations (rest_start ops) extensions)
  exact all.trans (.names extra last)

end SourcePreludeBranches

theorem source_prelude_branches {g h : graph.Graph} {ops : Slice prelude.Operation}
    {p : prelude.Prelude} (call : prelude.install g ops = .ok (p,h)) :
    ∀ (i : Nat) b, g.bodies.val.length ≤ i → h.bodies.val[i]? = some b →
      ∃ k, b.kind = .Native k ∧ b.pending = false := by
  intro i b fresh read
  obtain ⟨ks,eq⟩ := SourcePreludeBranches.installed call
  have found := congrArg (fun xs : List (graph.Definition × Bool) => xs[i]?) eq
  have bound : (g.bodies.val.map SourcePreludeBranches.tag).length ≤ i := by simpa using fresh
  simp only [List.getElem?_map,read,Option.map_some,List.getElem?_append_right bound] at found
  obtain ⟨k,_,same⟩ := Option.map_eq_some_iff.mp found.symm
  exact ⟨k,Prod.mk.inj same.symm⟩

end RustM4.SourceAdmission
