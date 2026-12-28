import Proofs.Reports

/-! Live weighted nesting and delimiter obligations are different
quantities. The native policy has enough live weight for the former
4096-unit source fragment. The reference policy is narrower. -/

namespace RustM3.Recovery

open Aeneas.Std katlang_kernel lexer reader diagnostics recovery RustM3.Layout RustM2

variable {p : Page} {r : Reader} {ds : List Diagnostic} {cap : Nat} {os : List End}

def allowance : Profile → Usize
  | .Native => 8192#usize
  | .Reference => 384#usize
  | .Nested used => core.num.Usize.saturating_sub 384#usize used

def initial (t : layout.Tape) (n : Notices) (profile : Profile) (o : Owed) : Reader :=
  ⟨t,0#usize,n,o,none,none,0#usize,false,none,none,0#usize,0#usize,allowance profile⟩

theorem start (t : layout.Tape) (n : Notices) (profile : Profile) :
    ∃ o, Reader.new t n profile = .ok (initial t n profile o) ∧ Matches o [] := by
  obtain ⟨o,get,ok⟩ := empty
  refine ⟨o,?_,ok⟩
  cases profile <;> simp [Reader.new,get,initial,allowance,reader.REFERENCE]

def under (r : Reader) (weight : Usize) :=
  { r with nesting := core.num.Usize.saturating_add r.nesting weight }

def over (r : Reader) (weight : Usize) :=
  { r with nesting := core.num.Usize.saturating_sub r.nesting weight }

theorem entered (r : Reader) (w : Usize)
    (fits : r.nesting.val + w.val ≤ r.maximum.val) :
    Reader.enter r w = .ok (true,under r w) ∧
    (under r w).nesting.val = r.nesting.val + w.val := by
  have le : r.nesting.val + w.val ≤ Usize.max := by
    apply fits.trans
    have := r.maximum.hmax
    simp [Usize.max,Usize.numBits] at this ⊢
    omega
  have bound : ¬r.maximum.val - r.nesting.val < w.val := by omega
  simp [Reader.enter,lift,under,UScalar.lt_equiv,sub_val,bound,add_val _ _ le]

theorem exceeded (h : Aligned p r.tape) (kept : Retains r.notes ds cap)
    (room : ds.length < Usize.max) (w : Usize)
    (valid : r.nesting.val ≤ r.maximum.val)
    (large : r.maximum.val < r.nesting.val+w.val) :
    ∃ n, Reader.enter r w = .ok (false,{r with notes := n,stopped := true}) ∧
      Retains n (ds ++ reports r (report .Nesting (p.word r.at.val).span)) cap := by
  obtain ⟨n,get,ok⟩ := here h kept room .Nesting
  have bound : r.maximum.val - r.nesting.val < w.val := by omega
  exact ⟨n,by simp [Reader.enter,lift,UScalar.lt_equiv,sub_val,bound,get],ok⟩

theorem exit (r : Reader) (w : Usize) :
    Reader.exit r w = .ok (over r w) ∧
    (over r w).nesting.val = r.nesting.val - w.val := by
  simp [Reader.exit,lift,over,sub_val]

theorem balanced (r : Reader) (w : Usize) (fits : r.nesting.val+w.val ≤ r.maximum.val) :
    over (under r w) w = r := by
  have eq := (entered r w fits).2
  have e : (over (under r w) w).nesting = r.nesting := by
    rw [eqval,(exit _ _).2,eq,Nat.add_sub_cancel]
  change core.num.Usize.saturating_sub (core.num.Usize.saturating_add r.nesting w) w = _ at e
  simp [over,under,e]

theorem begin (m : Matches r.owed os) (safe : os.length < Usize.max)
    (w : Usize) (e : End) (fits : r.nesting.val+w.val ≤ r.maximum.val) :
    ∃ o, Reader.begin r e w = .ok (true,{under r w with owed := o}) ∧ Matches o (e::os) := by
  obtain ⟨o,get,ok⟩ := push m e safe
  refine ⟨o,?_,ok⟩
  simp [Reader.begin,(entered r w fits).1,under,get]

theorem refused (h : Aligned p r.tape) (kept : Retains r.notes ds cap)
    (room : ds.length < Usize.max) (w : Usize) (e : End)
    (valid : r.nesting.val ≤ r.maximum.val)
    (large : r.maximum.val < r.nesting.val+w.val) :
    ∃ n, Reader.begin r e w = .ok (false,{r with notes := n,stopped := true}) ∧
      Retains n (ds ++ reports r (report .Nesting (p.word r.at.val).span)) cap := by
  obtain ⟨n,get,ok⟩ := exceeded h kept room w valid large
  exact ⟨n,by simp [Reader.begin,get],ok⟩

end RustM3.Recovery
