import Proofs.M4.NativeLists

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel Lowering RustM2

variable {base g : graph.Graph} {n : Nat}

theorem Ready.ascii (s : Ready base g (1+n)) (text : Slice U8) :
    ∃ i names, graph.Names.ascii g.names text = .ok (i,names) ∧
      Ready base {g with names} n := by
  obtain ⟨i,names,read,valid,_⟩ := s.named text
  exact ⟨i,names,read,valid⟩

private theorem argument (s : Ready base g (1+n)) (text : Slice U8)
    (skip : Bool) (v : Vec graph.Pattern) (small : v.val.length < 3)
    {args : List Argument} (raw : List.Forall₂ (Formal g) args v.val) :
    ∃ h w, (if skip then Result.ok (g,v) else do
      let (key,names) ← graph.Names.ascii g.names text
      let p ← prelude.parameter key .Normal
      let list ← alloc.vec.Vec.push v p
      Result.ok ({g with names},list)) = .ok (h,w) ∧
      Ready base h n ∧ h.bodies = g.bodies ∧ w.val.length ≤ v.val.length + 1 ∧
      List.Forall₂ (Formal h) (args ++ optional skip text .Normal) w.val := by
  cases skip with
  | true => exact ⟨g,v,rfl,s.less (by omega),rfl,by omega,by simpa [optional] using raw⟩
  | false =>
    obtain ⟨i,names,get,good,placed⟩ := s.named text
    obtain ⟨w,push,eq⟩ := RustM2.push v
      ⟨.Bind ⟨.New,none,i,.Normal,none,false,0#usize⟩,none,none⟩
      (by have := RustM2.room;omega)
    refine ⟨_,w,by simp [get,prelude.parameter,push],good,rfl,by simp [eq],?_⟩
    rw [eq]
    exact appendParameter .Normal raw placed.old placed.name

private theorem first (s : Ready base g (1+n)) (text : Slice U8) (skip : Bool)
    (k : graph.Contract) :
    ∃ (h : graph.Graph) (v : Vec graph.Pattern), (if skip then Result.ok (g,k,alloc.vec.Vec.new graph.Pattern) else do
      let isMeta : Bool ← (match k with
        | .Values => Result.ok false
        | .Loop => Result.ok true
        | .Callback => Result.ok false
        | .Math => Result.ok false
        | .Host => Result.ok false
        | .Load => Result.ok false
        | .Namespace => Result.ok false)
      let mode : graph.Mode ← if isMeta then Result.ok graph.Mode.Meta else Result.ok graph.Mode.Normal
      let (key,names) ← graph.Names.ascii g.names text
      let p ← prelude.parameter key mode
      let list ← alloc.vec.Vec.push (alloc.vec.Vec.new graph.Pattern) p
      Result.ok ({g with names},k,list)) = .ok (h,k,v) ∧
      Ready base h n ∧ h.bodies = g.bodies ∧ v.val.length ≤ 1 ∧
      List.Forall₂ (Formal h) (optional skip text (initialMode k)) v.val := by
  cases skip with
  | true => exact ⟨g,_,rfl,s.less (by omega),rfl,by simp,.nil⟩
  | false =>
    obtain ⟨i,names,get,good,placed⟩ := s.named text
    let m := initialMode k
    obtain ⟨v,push,eq⟩ := RustM2.push (alloc.vec.Vec.new graph.Pattern)
      ⟨.Bind ⟨.New,none,i,m,none,false,0#usize⟩,none,none⟩
      (by simp;have := RustM2.room;omega)
    refine ⟨_,v,?_,good,rfl,by simp [eq],?_⟩
    · cases k <;> simp [m,initialMode] at push <;> simp [get,prelude.parameter,push]
    rw [eq]
    exact .cons ⟨i,placed.name,rfl⟩ .nil

theorem signature_items (s : Prepared g (1+(1+(1+(1+(1+n))))))
    (k : graph.Contract) (a b c : Slice U8) :
    ∃ i h, prelude.signature g k a b c = .ok (i,h) ∧ Ready g h n ∧
      i.val = g.bodies.val.length ∧ Native h i k (inputs k a b c) [] := by
  have start := Ready.initial s
  simp only [prelude.signature,core.slice.Slice.is_empty,bind_ok]
  obtain ⟨h,v,run,ok,same,short,raw⟩ := first start a (decide (a.length = 0)) k
  erw [run,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨j,w,next,valid,held,few,raw2⟩ := argument ok b (decide (b.length = 0)) v (by omega) raw
  erw [next,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨l,x,last,ready,kept,_,raw3⟩ := argument valid c (decide (c.length = 0)) w (by omega) raw2
  erw [last,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨i,t,id,u,old,change,reserve,save,edit,pos,_,_,_,_,_,native,after⟩ :=
    native_slot ready k raw3
  rw [kept,held,same] at pos
  exact ⟨i,_,by simp only [reserve,save,edit,bind_ok,uncurry_apply_pair],after,pos,native⟩

theorem Ready.signature (s : Ready base g (1+(1+(1+(1+(1+n))))))
    (k : graph.Contract) (a b c : Slice U8) :
    ∃ i h, prelude.signature g k a b c = .ok (i,h) ∧ Ready base h n ∧
      g.bodies.val.length ≤ h.bodies.val.length := by
  obtain ⟨i,h,run,good,_⟩ := signature_items s.room k a b c
  exact ⟨i,h,run,s.extend good,good.length⟩

end RustM4.SourceImage.Allocation
