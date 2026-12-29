import Proofs.M4.NativeArguments
import Proofs.M4.NativeMember

/-! Charges for the shared native entry and the two public spellings
of each mathematical operation. Both publications use the same body. -/

namespace RustM4.SourceImage.Allocation

open Aeneas.Std katlang_kernel

variable {base g : graph.Graph} {n : Nat} {owner root : graph.Instance}

def descriptor (label : Slice U8) (k : graph.Contract) (a b c : Slice U8) : Entry :=
  ⟨bytes label,k,inputs k a b c⟩

theorem Ready.offered (s : Ready base g (n + 7)) (top : Owner base g owner)
    (label : Slice U8) (k : graph.Contract) (a b c : Slice U8) :
    ∃ (m : graph.Member) (i : graph.Instance) (h : graph.Graph),
      prelude.register g owner label k a b c = .ok (m,h) ∧ Ready base h n ∧
      i.val = g.bodies.val.length ∧ AddedTo g h owner [m] ∧
      Offers h owner (descriptor label k a b c) (m,i) := by
  have space : Ready g g (1+(1+(1+(1+(1+(1+(1+n))))))) := Ready.initial (s.room.restrict (by omega))
  obtain ⟨i,names,read,ok,spelling⟩ := space.named label
  obtain ⟨body,u,call,valid,atBody,native⟩ := signature_items ok.room k a b c
  have before := ok.extend valid
  have key := valid.holds.2.2.2.2.2.2.1 _ _ spelling.name
  obtain ⟨m,h,put,good,added,decl⟩ :=
    (s.extend before).published (top.later before.length) key body
  have diff : body ≠ owner := by
    change body.val = g.bodies.val.length at atBody
    intro eq
    subst body
    exact (Nat.ne_of_lt top.valid) atBody
  exact ⟨m,body,h,by simp only [prelude.register,read,bind_ok,uncurry_apply_pair,call,put],
    good,atBody,(AddedTo.initial before owner).trans added,decl,added.other _ _ _ _ diff native⟩

theorem Ready.register (s : Ready base g (n + 7)) (top : Owner base g owner)
    (label : Slice U8) (k : graph.Contract) (a b c : Slice U8) :
    ∃ m h, prelude.register g owner label k a b c = .ok (m,h) ∧ Ready base h n ∧
      g.bodies.val.length ≤ h.bodies.val.length := by
  obtain ⟨m,_,h,run,ok,_,delta,_⟩ := s.offered top label k a b c
  exact ⟨m,h,run,ok,delta.length⟩

theorem Ready.dual (s : Ready base g (n + 9)) (top : Owner base g owner)
    (ns : Owner base g root) (formal short a b : Slice U8) :
    ∃ (m l : graph.Member) (i : graph.Instance) (h t : graph.Graph),
      prelude.math g owner root formal short a b = .ok t ∧ Ready base t n ∧
      i.val = g.bodies.val.length ∧ AddedTo g h root [m] ∧ AddedTo h t owner [l] ∧
      Offers t root (descriptor formal .Math a b (Array.to_slice (Aeneas.Std.Array.empty U8))) (m,i) ∧
      SourceImage.Declares t owner (bytes short) l i := by
  have space : Ready g g (1+(1+(1+(1+(1+(1+(1+(1+(1+n))))))))) :=
    Ready.initial (s.room.restrict (by omega))
  obtain ⟨body,u,call,valid,pos,native⟩ := signature_items space.room .Math a b
    (Array.to_slice (Aeneas.Std.Array.empty U8))
  have differs : body ≠ root ∧ body ≠ owner := by
    constructor
    · intro eq;subst body;exact (Nat.ne_of_lt ns.valid) pos
    · intro eq;subst body;exact (Nat.ne_of_lt top.valid) pos
  obtain ⟨i,names,read,ok,spelling⟩ := (Ready.initial valid.room).named formal
  have first := valid.extend ok
  obtain ⟨m,h,put,good,larger,decl⟩ := (s.extend first).published (ns.later first.length)
    spelling.name body
  have initial := (AddedTo.initial first root).trans larger
  obtain ⟨j,table,next,ready,label⟩ := (Ready.initial good.room).named short
  obtain ⟨l,v,add,done,last,lower⟩ := (good.extend ready).published
    (top.later (initial.length.trans ready.length)) label.name body
  have final := (AddedTo.initial ready owner).trans last
  refine ⟨m,l,body,h,v,by simp only [prelude.math,lift,bind_ok,uncurry_apply_pair,
    call,read,put,next,add],done,pos,initial,final,?_,lower⟩
  exact final.still ⟨decl,larger.other _ _ _ _ differs.1 (native.later ok.holds)⟩ differs.2

theorem Ready.math (s : Ready base g (n + 9)) (top : Owner base g owner)
    (ns : Owner base g root) (formal short a b : Slice U8) :
    ∃ h, prelude.math g owner root formal short a b = .ok h ∧ Ready base h n ∧
      g.bodies.val.length ≤ h.bodies.val.length := by
  obtain ⟨_,_,_,_,v,run,good,_,first,last,_⟩ := s.dual top ns formal short a b
  exact ⟨v,run,good,first.length.trans last.length⟩

end RustM4.SourceImage.Allocation
