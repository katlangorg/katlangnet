import Proofs.M4.NativeSeries
import Proofs.M4.Intern

/-! Variable costs of the operations supplied by the caller. Reusing an
interned spelling still fits the bound for a fresh one. -/

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel RustM2

variable {base g : graph.Graph} {n : Nat} {owner : graph.Instance}

private theorem parameters {xs : List (Vec U16)} {iter : Iter (Vec U16)}
    (rest : Rest iter xs) (v : Vec graph.Pattern)
    (small : v.val.length + xs.length ≤ Usize.max)
    (s : Ready base g (xs.length+n)) {before : List Argument}
    (raw : List.Forall₂ (Formal g) before v.val) :
    ∃ names list, prelude.operation_loop iter g.names v = .ok (names,list) ∧
      Ready base {g with names} n ∧ Words.Embeds g.names names ∧
        List.Forall₂ (Formal {g with names})
          (before ++ xs.map (fun x => (x.val,graph.Mode.Normal))) list.val := by
  induction xs generalizing iter v g before with
  | nil =>
    rw [prelude.operation_loop,exhausted rest]
    exact ⟨g.names,v,by simp,by simpa using s,Words.Embeds.refl _,by simpa using raw⟩
  | cons x xs ih =>
    obtain ⟨j,get,tail⟩ := RustM2.more rest
    rw [List.length_cons] at small s
    have cap : Ready base g (1+(xs.length+n)) := s.less (by omega)
    obtain ⟨key,names,write,atKey⟩ := Words.intern cap.room.indexed
      (by have := cap.room.space.words;omega) (alloc.vec.Vec.deref x)
    obtain ⟨w,push,eq⟩ := RustM2.push v
      ⟨.Bind ⟨.New,none,key,.Normal,none,false,0#usize⟩,none,none⟩ (by omega)
    have added : List.Forall₂ (Formal {g with names})
        (before ++ [(x.val,graph.Mode.Normal)]) w.val := by
      rw [eq]
      exact appendParameter .Normal raw atKey.old (by simpa using atKey.name)
    obtain ⟨y,z,run,good,kept,items⟩ := ih tail w (by simp [eq];omega) (cap.word atKey) added
    rw [prelude.operation_loop,get]
    exact ⟨y,z,by simp [write,prelude.parameter,push,run],good,atKey.old.trans kept,by simpa using items⟩

theorem Ready.externalEntry (op : prelude.Operation) (top : Owner base g owner)
    (s : Ready base g (4 + op.parameters.val.length + n)) :
    ∃ (m : graph.Member) (i : graph.Instance) (h : graph.Graph), prelude.operation g owner op = .ok h ∧ Ready base h n ∧
      i.val = g.bodies.val.length ∧ AddedTo g h owner [m] ∧
      Offers h owner (externalOp op) (m,i) := by
  have cap : Ready g g (1+(op.parameters.val.length+(1+(1+(1+n))))) := Ready.initial (s.room.restrict (by omega))
  obtain ⟨key,names,write,ok⟩ := Words.intern cap.room.indexed
    (by have := cap.room.space.words;omega) (alloc.vec.Vec.deref op.name)
  obtain ⟨table,v,build,ready,emb,raw⟩ := parameters (base := g) (before := [])
    (g := {g with names}) (n := 1+(1+(1+n))) (rest_start (alloc.vec.Vec.deref op.parameters))
    (alloc.vec.Vec.new _) (by simp) (by simpa using cap.word ok) .nil
  obtain ⟨i,a,ps,b,entry,change,reserve,call,update,pos,_,_,_,_,_,native,good⟩ :=
    native_slot (Ready.initial ready.room) .Host raw
  let t := change {entry with parameters := ps}
  have before : Ready g t (1+n) := ready.extend good
  have label : Words.Spells t.names key (.text op.name.val) :=
    good.holds.2.2.2.2.2.2.1 _ _ (emb _ _ (by simpa using ok.name))
  obtain ⟨m,u,add,final,last,decl⟩ := (s.extend before).published (top.later before.length) label i
  have diff : i ≠ owner := by
    change i.val = g.bodies.val.length at pos
    intro eq
    subst i
    exact (Nat.ne_of_lt top.valid) pos
  refine ⟨m,i,u,?_,final,pos,(AddedTo.initial before owner).trans last,
    decl,last.other _ _ _ _ diff (by simpa [externalOp,t] using native)⟩
  simp only [prelude.operation,write,bind_ok,core.slice.Slice.iter,uncurry_apply_pair,
    build,reserve,call,update]
  simp only [t] at add
  rw [add,bind_ok]
  rfl

theorem Ready.operation (op : prelude.Operation) (top : Owner base g owner)
    (s : Ready base g (4 + op.parameters.val.length + n)) :
    ∃ h, prelude.operation g owner op = .ok h ∧ Ready base h n ∧
      g.bodies.val.length ≤ h.bodies.val.length := by
  obtain ⟨_,_,h,run,valid,_,added,_⟩ := s.externalEntry op top
  exact ⟨h,run,valid,added.length⟩

def cost (ops : List prelude.Operation) :=
  4 * ops.length + (ops.map (·.parameters.val.length)).sum

theorem Ready.extensions {iter : Iter prelude.Operation} {ops}
    (rest : Rest iter ops) (top : Owner base g owner) (s : Ready base g (cost ops + n)) :
    ∃ h ids, prelude.install_loop iter g owner = .ok h ∧ Ready base h n ∧
      Series g h owner (ops.map externalOp) ids := by
  induction ops generalizing iter g with
  | nil =>
    rw [prelude.install_loop,exhausted rest]
    exact ⟨g,[],by simp,by simpa [cost] using s,Series.empty _ _ s.room⟩
  | cons op ops ih =>
    obtain ⟨j,get,tail⟩ := RustM2.more rest
    have adjust : cost (op::ops) + n = 4 + op.parameters.val.length + (cost ops + n) :=
      by simp [cost];omega
    rw [adjust] at s
    obtain ⟨m,i,h,one,ok,pos,delta,entry⟩ := s.externalEntry op top
    obtain ⟨u,ids,others,done,entries⟩ := ih tail (top.later delta.length) ok
    rw [prelude.install_loop,get]
    exact ⟨u,(m,i)::ids,by simp [one,others],done,Series.cons pos top.valid delta entry entries⟩

theorem Ready.operations {iter : Iter prelude.Operation} {ops}
    (rest : Rest iter ops) (top : Owner base g owner) (s : Ready base g (cost ops + n)) :
    ∃ h, prelude.install_loop iter g owner = .ok h ∧ Ready base h n ∧
      g.bodies.val.length ≤ h.bodies.val.length := by
  obtain ⟨h,_,run,good,all⟩ := s.extensions rest top
  exact ⟨h,run,good,all.delta.length⟩

end RustM4.SourceImage.Allocation
