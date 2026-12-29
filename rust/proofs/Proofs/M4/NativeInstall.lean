import Proofs.M4.FixedPrelude
import Proofs.M4.NativeInstalled
import Proofs.M4.NativeMath
import Proofs.M4.NativeOperations
import Proofs.M4.CallerTables

/-! Cover every call to the production prelude installer. The reserved
space includes an arbitrary tail for recovery and later allocations. -/

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel Lowering RustM2 RustM2.Encoding

variable {base g : graph.Graph} {n : Nat}

private theorem intrinsics (ready : Ready g g (1+(1+(1+(1+n))))) (a b c d : Slice U8) :
    ∃ i x j y k z l t, graph.Names.ascii g.names a = .ok (i,x) ∧
      graph.Names.ascii x b = .ok (j,y) ∧ graph.Names.ascii y c = .ok (k,z) ∧
      graph.Names.ascii z d = .ok (l,t) ∧ Ready g {g with names := t} n ∧
      Words.Spells t i (.text (bytes a)) ∧ Words.Spells t j (.text (bytes b)) ∧
      Words.Spells t k (.text (bytes c)) ∧ Words.Spells t l (.text (bytes d)) := by
  obtain ⟨i,x,one,p,u⟩ := ready.named a
  obtain ⟨j,y,two,q,v⟩ := p.named b
  obtain ⟨k,z,three,r,s⟩ := q.named c
  obtain ⟨l,t,four,w,f⟩ := r.named d
  exact ⟨i,x,j,y,k,z,l,t,one,two,three,four,w,
    f.old _ _ (s.old _ _ (v.old _ _ u.name)),f.old _ _ (s.old _ _ v.name),
    f.old _ _ s.name,f.name⟩

private theorem fixed {s t a b c : Slice U8}
    (ready : Ready base g (354+n)) :
    ∃ owner g₁ g₂ directive g₃ math g₄ key names m g₅ g₆,
      graph.Graph.slot g (.Native .Namespace) = .ok (owner,g₁) ∧
      prelude.builtins g₁ owner = .ok g₂ ∧
      prelude.register g₂ owner s .Load a b c = .ok (directive,g₃) ∧
      graph.Graph.slot g₃ (.Native .Namespace) = .ok (math,g₄) ∧
      graph.Names.ascii g₄.names t = .ok (key,names) ∧
      prelude.member {g₄ with names} owner key math = .ok (m,g₅) ∧
      prelude.mathematics g₅ owner math = .ok g₆ ∧ Ready base g₆ n ∧ Owner base g₆ owner ∧
      (Reserved base → descriptor s .Load a b c = plain "load" ["url"] .Load →
        bytes t = units "Math" → ∃ i ids ps, WithMath g₅ owner math directive m ids i ∧
          Pairs g₅ g₆ owner math functions ps) := by
  have space : Ready base g (1+((1+(1+(1+(n+189))))+7+154)) := ready.less (by omega)
  obtain ⟨owner,g₁,one,p,top,_⟩ := space.body .Namespace
  obtain ⟨g₂,ids,two,q,builtins⟩ := p.standard top
  have valid := top.later (h := g₂) builtins.delta.length
  obtain ⟨directive,i,g₃,three,r,pos,load,offer⟩ := q.offered valid s .Load a b c
  have main := valid.later (h := g₃) load.length
  obtain ⟨math,g₄,four,v,ns,_⟩ := (Ready.initial r.room).body .Namespace
  obtain ⟨key,names,five,x,word⟩ := v.named t
  have current := main.later (h := {g₄ with names}) x.length
  obtain ⟨m,g₅,six,y,step,decl⟩ := (r.extend x).published current word.name math
  have upper := current.later (h := g₅) step.length
  have inner : Owner base g₅ math := ⟨r.length.trans ns.fresh,ns.valid.trans_le step.length⟩
  have diff : owner ≠ math := by
    intro eq
    have old := main.valid
    rw [eq] at old
    exact (Nat.not_lt_of_le ns.fresh) old
  obtain ⟨g₆,ps,seven,z,paired⟩ := y.pairs upper inner diff
  refine ⟨owner,g₁,g₂,directive,g₃,math,g₄,key,names,m,g₅,g₆,
    one,two,three,four,five,six,seven,z,upper.later paired.delta.length,?_⟩
  intro blank directiveName label
  obtain ⟨_,emptyTop⟩ := namespace_slot space.room (ready.holds.reserved blank) one
  rw [directiveName] at offer
  have core := CoreMembers.start emptyTop top.valid builtins pos load offer
  obtain ⟨rootPos,entry⟩ := namespace_slot r.room
    (r.holds.reserved blank) four
  rw [label] at decl
  have named := (Ready.initial v.room).word word
  have group := step.other _ _ _ _ (Ne.symm diff) (entry.later named.holds)
  exact ⟨i,ids,ps,core.math rootPos inner.valid
    ((AddedTo.initial x owner).trans step) group decl,paired⟩

private theorem assemble (ops : Slice prelude.Operation) (s t a b c x y z u : Slice U8)
    (ready : Ready base g (358 + cost ops.val + n)) :
    ∃ p h, (do
      let (owner,g₁) ← graph.Graph.slot g (.Native .Namespace)
      let g₂ ← prelude.builtins g₁ owner
      let (directive,g₃) ← prelude.register g₂ owner s .Load a b c
      let (math,g₄) ← graph.Graph.slot g₃ (.Native .Namespace)
      let (key,names) ← graph.Names.ascii g₄.names t
      let (_,g₅) ← prelude.member {g₄ with names} owner key math
      let g₆ ← prelude.mathematics g₅ owner math
      let g₇ ← prelude.install_loop ⟨ops,0⟩ g₆ owner
      let (i,a₁) ← graph.Names.ascii g₇.names x
      let (j,a₂) ← graph.Names.ascii a₁ y
      let (k,a₃) ← graph.Names.ascii a₂ z
      let (l,a₄) ← graph.Names.ascii a₃ u
      Result.ok ((⟨owner,math,directive,i,j,k,l⟩ : prelude.Prelude),
        {g₇ with names := a₄})) = .ok (p,h) ∧ Ready base h n ∧
      (Reserved base → descriptor s .Load a b c = plain "load" ["url"] .Load →
        bytes t = units "Math" → bytes x = units "string" → bytes y = units "Algorithm" →
        bytes z = units "Invoke" → bytes u = units "Arguments" → Catalogue h p ops) := by
  obtain ⟨owner,_,_,_,_,_,_,_,_,_,_,_,one,two,three,four,five,six,seven,r,top,book⟩ :=
    fixed (s := s) (t := t) (a := a) (b := b) (c := c) (n := cost ops.val+(1+(1+(1+(1+n)))))
      (ready.less (by omega))
  obtain ⟨_,_,eight,final,host⟩ := r.extensions (rest_start ops) top
  obtain ⟨_,_,_,_,_,_,_,_,a₁,a₂,a₃,a₄,left,str,alg,inv,args⟩ :=
    intrinsics (Ready.initial final.room) x y z u
  simp only [one,two,three,four,five,six,seven,eight,a₁,a₂,a₃,a₄,bind_tc_ok]
  refine ⟨_,_,rfl,final.extend left,?_⟩
  intro blank directive math text algorithm invoke arguments
  obtain ⟨_,_,_,core,pairs⟩ := book blank directive math
  rw [text] at str
  rw [algorithm] at alg
  rw [invoke] at inv
  rw [arguments] at args
  exact core.finish pairs host left.holds str alg inv args

private theorem complete {r : Result (prelude.Prelude × graph.Graph)}
    {after post : prelude.Prelude → graph.Graph → Prop}
    (run : ∃ p h, r = .ok (p,h) ∧ Ready g h n ∧ post p h)
    (use : ∀ p h, post p h → after p h) :
    ∃ p h, r = .ok (p,h) ∧ Ready g h n ∧ after p h := by
  obtain ⟨p,h,call,ready,fact⟩ := run
  exact ⟨p,h,call,ready,use p h fact⟩

private theorem project {r : Result (prelude.Prelude × graph.Graph)}
    {post : prelude.Prelude → graph.Graph → Prop}
    (run : ∃ p h, r = .ok (p,h) ∧ Ready g h n ∧ post p h) :
    ∃ p h, r = .ok (p,h) ∧ Ready g h n := by
  obtain ⟨p,h,call,ready,_⟩ := run
  exact ⟨p,h,call,ready⟩

theorem install (ops : Slice prelude.Operation) (space : Prepared g (358 + cost ops.val + n)) :
    ∃ p h, prelude.install g ops = .ok (p,h) ∧ Ready g h n := by
  simp only [prelude.install,lift,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact project (assemble ops _ _ _ _ _ _ _ _ _ (Ready.initial space))

theorem catalogue (ops : Slice prelude.Operation) (space : Prepared g (358 + cost ops.val + n))
    (blank : Reserved g) :
    ∃ p h, prelude.install g ops = .ok (p,h) ∧ Ready g h n ∧ Catalogue h p ops := by
  simp only [prelude.install,lift,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  refine complete (assemble ops _ _ _ _ _ _ _ _ _ (Ready.initial space)) ?_
  intro p h book
  exact book blank rfl rfl rfl rfl rfl rfl

theorem caller {ops : Slice prelude.Operation} {inputs} (fit : CallerTables.Fits ops inputs) :
    358 + cost ops.val + 65536 ≤ Usize.max := by
  have large : 4294967295 ≤ Usize.max := by
    rcases Usize.bounds_eq with h|h <;> rw [h] <;> simp [U32.max,U64.max,U32.numBits,U64.numBits]
  simp only [CallerTables.Fits] at fit
  unfold cost
  omega

end RustM4.SourceImage.Allocation
