import Proofs.M4.SourceSheetResolutionPresentation

/-! The prelude owner uses the original pattern sentinel. An empty list alone would not give its address. Registration
of a signature edits the new slot, and declaring a member changes only
the owner's member vector. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

variable {g h : graph.Graph} {i j : graph.Instance}

private def Zero (g : graph.Graph) (i : graph.Instance) :=
  ∃ x, g.bodies.val[i.val]? = some x ∧ x.parameters = 0#usize

private theorem slot {k} (run : graph.Graph.slot g k = .ok (i,h)) :
    Zero h i ∧ (∀ j, Zero g j → Zero h j) := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at run
  obtain ⟨v,push,run⟩ := returned run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  constructor
  · change ∃ x, v.val[(alloc.vec.Vec.len g.bodies).val]? = some x ∧ _
    rw [Host.pushedAny push,alloc.vec.Vec.len_val,List.getElem?_append_right le_rfl,Nat.sub_self]
    exact ⟨_,rfl,rfl⟩
  rintro j ⟨x,hit,empty⟩
  refine ⟨x,?_,empty⟩
  change v.val[j.val]? = _
  rwa [Host.pushedAny push,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]

private theorem member {a b key m} (run : prelude.member g a key b = .ok (m,h))
    (ok : Zero g i) : Zero h i := by
  unfold prelude.member graph.Graph.declare at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨y,_⟩,write,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf write
  obtain ⟨x,get,nil⟩ := ok
  simp only [Zero,Lowering.put,RustM3.write_val]
  by_cases eq : a.val = i.val
  · rw [←eq] at get ⊢
    cases Option.some.inj (get.symm.trans read)
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).1]
    exact ⟨_,rfl,nil⟩
  rw [List.getElem?_set_ne eq]
  exact ⟨_,get,nil⟩

private theorem signature {kind a b c} (run : prelude.signature g kind a b c = .ok (j,h))
    (ok : Zero g i) : Zero h i := by
  unfold prelude.signature at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨v,_,_⟩,one,run⟩ := returned run
  have first : v.bodies = g.bodies := by
    split at one
    · cases Result.ok_injective one; rfl
    obtain ⟨_,_,one⟩ := returned one
    obtain ⟨_,_,one⟩ := returned one
    obtain ⟨⟨_,_⟩,_,one⟩ := returned one
    obtain ⟨_,_,one⟩ := returned one
    obtain ⟨_,_,one⟩ := returned one
    cases Result.ok_injective one; rfl
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨w,_⟩,two,run⟩ := returned run
  have second : w.bodies = v.bodies := by
    split at two
    · cases Result.ok_injective two; rfl
    obtain ⟨⟨_,_⟩,_,two⟩ := returned two
    obtain ⟨_,_,two⟩ := returned two
    obtain ⟨_,_,two⟩ := returned two
    cases Result.ok_injective two; rfl
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨z,_⟩,three,run⟩ := returned run
  have third : z.bodies = w.bodies := by
    split at three
    · cases Result.ok_injective three; rfl
    obtain ⟨⟨_,_⟩,_,three⟩ := returned three
    obtain ⟨_,_,three⟩ := returned three
    obtain ⟨_,_,three⟩ := returned three
    cases Result.ok_injective three; rfl
  obtain ⟨⟨key,u⟩,newBody,run⟩ := returned run
  obtain ⟨⟨_,t⟩,list,run⟩ := returned run
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf write
  have earlier : Zero z i := by unfold Zero; rw [third,second,first]; exact ok
  obtain ⟨x,read,nil⟩ := (slot newBody).2 _ earlier
  have before := (List.getElem?_eq_some_iff.mp earlier.choose_spec.1).1
  have diff : key.val ≠ i.val := by rw [(Lowering.SlotCount.slot newBody).1]; omega
  rw [graph.Graph.signature] at list
  obtain ⟨_,_,list⟩ := returned list
  obtain ⟨_,_,list⟩ := returned list
  cases Result.ok_injective list
  refine ⟨x,?_,nil⟩
  simp only [Lowering.put,RustM3.write_val,List.getElem?_set_ne diff]
  exact read

private theorem register {a b c d k m} (run : prelude.register g j a k b c d = .ok (m,h))
    (ok : Zero g i) : Zero h i := by
  rw [prelude.register] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  exact member run (signature make ok)

private theorem paired {a b c d k} (run : prelude.math g j k a b c d = .ok h)
    (ok : Zero g i) : Zero h i := by
  rw [prelude.math] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,pub,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,plain,run⟩ := returned run
  cases Result.ok_injective run
  have one := signature make ok
  have two := member pub (i := i) one
  exact member plain two

private def Keeps (i : graph.Instance) (g : graph.Graph) (x : Result graph.Graph) :=
  ∀ h, x = .ok h → Zero g i → Zero h i

private theorem next {a b c d k} {f : graph.Member × graph.Graph → Result graph.Graph}
    (tail : ∀ m h, Keeps i h (f (m,h))) :
    Keeps i g (Aeneas.Std.bind (prelude.register g j a k b c d) f) := by
  intro z run ok
  obtain ⟨⟨m,u⟩,call,run⟩ := returned run
  exact tail m u z run (register call ok)

set_option maxHeartbeats 3400000 in
private theorem standard (g : graph.Graph) (i : graph.Instance) :
    Keeps i g (prelude.builtins g i) := by
  simp only [prelude.builtins,lift,bind_ok]
  repeat
    refine next ?_
    intro _ _
  intro z run ok
  cases Result.ok_injective run
  exact ok

private theorem pair {a b c d k} {f : graph.Graph → Result graph.Graph}
    (tail : ∀ h, Keeps i h (f h)) :
    Keeps i g (Aeneas.Std.bind (prelude.math g j k a b c d) f) := by
  intro z run ok
  obtain ⟨u,call,run⟩ := returned run
  exact tail u z run (paired call ok)

set_option maxHeartbeats 3400000 in
private theorem functions (g : graph.Graph) (i j : graph.Instance) :
    Keeps i g (prelude.mathematics g i j) := by
  simp only [prelude.mathematics,lift,bind_ok]
  repeat
    refine pair ?_
    intro _
  exact fun _ run => paired run

private theorem install {p} (call : prelude.install g blank = .ok (p,h)) : Zero h p.owner := by
  simp only [prelude.install,lift,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at call
  obtain ⟨⟨owner,base⟩,first,call⟩ := returned call
  obtain ⟨_,std,call⟩ := returned call
  obtain ⟨⟨_,_⟩,load,call⟩ := returned call
  obtain ⟨⟨math,_⟩,ns,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,top⟩,key,call⟩ := returned call
  obtain ⟨_,pairs,call⟩ := returned call
  obtain ⟨_,extensions,call⟩ := returned call
  iterate 4 obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  cases Result.ok_injective call
  have rest : Rest (α := prelude.Operation) ⟨blank,0⟩ [] := by simp [Rest,show blank.val = [] from rfl]
  rw [prelude.install_loop,exhausted rest,bind_ok] at extensions
  cases Result.ok_injective extensions
  have before := register load (standard base owner _ std (slot first).1)
  have endAt := functions top owner math _ pairs (member key ((slot ns).2 _ before))
  exact endAt

theorem Opening.outer (o : Opening) :
    ∃ a, o.l.program.bodies.val[o.l.prelude.owner.val]? = some a ∧
      a.kind = .Native .Namespace ∧ a.parameters = 0#usize := by
  obtain ⟨_,read,load,_⟩ := o.entry.acquired
  obtain ⟨_,_,_,_,_,empty,append,_,_,_,put,_,_,_,_,_,_,_,_,_,_,_,cat,_⟩ :=
    SourceImage.no_table_image read blank_fits load
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨x,_,get,kind,_⟩,_⟩ := cat
  obtain ⟨_,_,again,base,budget,_⟩ := ParserRoom.Meter.parser_storage o.t lexer.MAX_NOTICES .Native
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := SourceImage.initial base budget
    (SourceImage.sufficient (SourceImage.allocation_room read) blank_fits)
  obtain ⟨_,_,actual,_,_,_,_,new⟩ := Configured.Absent.loaded stage
    (Configured.Absent.indexed stage blank_fits read (ParserRoom.Extent.indices read)).1
    (Configured.Absent.indexed stage blank_fits read (ParserRoom.Extent.indices read)).2 .Native ordinary
  cases Result.ok_injective (actual.symm.trans load)
  cases Result.ok_injective (empty.symm.trans stage.first)
  cases (Prod.mk.inj (Result.ok_injective (append.symm.trans stage.appended))).2
  have pairEq := Prod.mk.inj (Result.ok_injective (put.symm.trans stage.install))
  have old := install put
  rw [pairEq.2] at old
  have now := (slot new).2 _ old
  obtain ⟨y,at_,zero⟩ := now
  cases Option.some.inj (get.symm.trans at_)
  exact ⟨_,get,kind,zero⟩

theorem Printed.outer {o : Opening} {r : Analysis} {u : Move} (image : Printed o r u) :
    ∀ x, r.program.bodies.val[o.l.prelude.owner.val]? = some x → x.parameters = 0#usize := by
  obtain ⟨a,hit,native,head⟩ := o.outer
  obtain ⟨_,get,_,_,_,formal,_⟩ := image.moved.bodies _ _ hit
  intro x read
  cases Option.some.inj (get.symm.trans read)
  exact (formal (.inr native)).trans head

end RustM4.Sheet.SourceSheetResolution
