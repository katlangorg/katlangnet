import Proofs.Describe
import Proofs.Terminal

/-! The cache for declaration lookahead is built on the genuine filtered
token stream. Each recursive step extends the indexed suffix by one.
This includes hostile cases with no successful lookahead at all. -/
namespace RustM3.Layout
open Aeneas.Std katlang_kernel lexer RustM2

variable {p : Page} {t : layout.Tape}

theorem Pending.site {es : List layout.Entry} {k} (h : Pending k es)
    {i : Nat} {e : layout.Entry} (get : es[i]? = some e) :
    e.barrier.val = k+i ∧ e.run_end.val = k+i ∧ e.head = .None := by
  induction h generalizing i with
  | nil => simp at get
  | cons a b c _ ih =>
    cases i with
    | zero =>
      simp at get
      subst e
      exact ⟨a,b,c⟩
    | succ i =>
      obtain ⟨x,y,z⟩ := ih (i := i) (by simpa using get)
      exact ⟨by omega,by omega,z⟩

theorem Aligned.begin (h : Aligned p t) (fresh : Pending 0 t.entries.val) :
    Indexed h t.end.val := by
  constructor
  · intro j low high
    have eq := (fresh.site (h.site j)).1
    have hj := le_antisymm low high
    subst j
    rw [eq,Nat.zero_add,min_self]
    exact .atEnd p _ (.inr ((p.final _).mpr h.last.ge))
  · intro j low high
    omega
  · intro j low
    rw [(fresh.site (h.site j)).2.2]
    have last := (p.final j).mpr (h.last.ge.trans low)
    exact .other (by simp [starter,named,last])

theorem fill {t : layout.Tape} (h : Aligned p t) (i : Usize) (le : i.val ≤ t.end.val)
    (ready : Indexed h i.val) :
    ∃ v, layout.Tape.index_heads_loop t.entries t.tokens t.end i = .ok v ∧
      ∃ h' : Aligned p {t with entries := v}, Indexed h' 0 := by
  rw [layout.Tape.index_heads_loop]
  by_cases zero : i.val = 0
  · exact ⟨t.entries,by simp [UScalar.lt_equiv,zero],h,zero ▸ ready⟩
  let prev := core.num.Usize.saturating_sub i 1#usize
  have one : prev.val+1 = i.val := by rw [show prev.val = _ from sub_val i 1#usize];simp;omega
  have lt : prev.val < t.end.val := by omega
  rw [←one] at ready
  obtain ⟨e,describe,same,fact⟩ := describe h lt ready
  have align := h.replace prev e lt same
  have next := advance h lt ready fact align
  obtain ⟨v,run,ok⟩ := fill align prev lt.le next
  refine ⟨v,?_,ok⟩
  have positive : i > 0#usize := by simp [UScalar.lt_equiv];omega
  have read := h.site prev.val
  rw [min_eq_left lt.le] at read
  simp only [positive,ite_true,index_prev,bind_ok,←show prev = core.num.Usize.saturating_sub i 1#usize from rfl,describe,lift]
  change t.entries.slice.val[prev.val]? = _ at read
  simpa [alloc.vec.Vec.deref_mut,core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut,read,patch,write] using run
termination_by i.val
decreasing_by exact Nat.lt_of_succ_le one.le

theorem prepare (tokens : Vec Token) (full : significant tokens.val = p.full) :
    ∃ t, layout.Tape.new tokens = .ok t ∧ t.tokens = tokens ∧
      ∃ h : Aligned p t, Indexed h 0 := by
  obtain ⟨es,get,view,fresh⟩ := visible (alloc.vec.Vec.deref tokens)
  rw [deref_val] at view
  let i := core.num.Usize.saturating_sub (alloc.vec.Vec.len es) 1#usize
  let t : layout.Tape := ⟨es,tokens,i⟩
  have eq : i.val = p.words.length := by
    have size := view.count
    simp [full,Page.full] at size
    simp [i,sub_val,size]
  have h : Aligned p t := ⟨full,eq,view⟩
  obtain ⟨v,run,ok⟩ := fill h i le_rfl (h.begin fresh)
  refine ⟨{t with entries := v},?_,rfl,ok⟩
  simp only [layout.Tape.new,layout.Tape.index_heads,get,bind_ok,lift]
  change layout.Tape.index_heads_loop es tokens i i = Result.ok v at run
  simp only [i] at run
  simp only [run,bind_ok]
  rfl

theorem prepared (tokens : Vec Token) {xs ns ds}
    (lex : Lex.Spells xs 0 1 1 0 tokens.val ns ds) :
    ∃ (t : layout.Tape) (p : Page), layout.Tape.new tokens = .ok t ∧ t.tokens = tokens ∧
      p.words.length ≤ xs.length ∧ p.eof.span.start.val = xs.length ∧
      p.eof.span.end.val = xs.length ∧ ∃ h : Aligned p t, Indexed h 0 := by
  obtain ⟨p,full,len,start,stop⟩ := Lex.page lex
  obtain ⟨t,get,eq,ok⟩ := prepare tokens full
  exact ⟨t,p,get,eq,len,start,stop,ok⟩

end RustM3.Layout
