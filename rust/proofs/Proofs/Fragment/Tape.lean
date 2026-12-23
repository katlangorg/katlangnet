import Proofs.Fragment.Tokens
import Proofs.Introducer
import Proofs.Boot

/-! Transporting physical lines. Every significant M2 terminal has
the same position in both the raw tape and the indexed page. No bad
character, comment or lexical fault is introduced. -/

namespace RustM3.Fragment

section

open Aeneas.Std katlang_kernel lexer RustM2 Layout

structure Clean (p : Page) (t : layout.Tape) : Prop extends Aligned p t where
  indexed : Indexed toAligned 0
  intact : ∀ i, i < p.words.length → (p.word i).fault = none
  clear : ∀ i, (toAligned.cell i).bad = none ∧ (toAligned.cell i).faults.val = 0

variable {p : Page} {t : layout.Tape} {i j line : Nat} {ts : List Tok}

private theorem perfect {ys : List Token} {start f : Nat} {b : Option Nat} {xs}
    (h : View ys start b f xs)
    (ok : ∀ y ∈ ys, skipped y = false ∧ countFault y = 0)
    (noBad : b = none) (noErr : f = 0) :
    ∀ x ∈ xs, x.2.1 = none ∧ x.2.2 = 0 := by
  induction h with
  | done => simp
  | skip he _ _ => have bad := (ok _ (List.mem_cons_self ..)).1;simp [he] at bad
  | keep _ _ ih =>
    obtain ⟨_,err⟩ := ok _ (List.mem_cons_self ..)
    intro x mem
    rcases List.mem_cons.mp mem with rfl|e
    · simp [noBad,noErr,err]
    exact ih (fun y hy => ok y (List.mem_cons_of_mem _ hy)) rfl (by simp [noErr,err]) x e

theorem clean (h : Aligned p t) (ready : Indexed h 0)
    (end' : ∀ eof, t.tokens.val.getLast? = some eof → eof.fault = none)
    (lex : Finishes ts line t.tokens.val) :
    Clean p t ∧ p.words.map observed = stamp line ts ∧ p.eof.line.val = endLine line ts := by
  obtain ⟨ys,eof,all,last,l,stamps,good⟩ := lex
  have final := end' eof (by simp [all])
  have plain : ∀ x ∈ t.tokens.val, skipped x = false ∧ countFault x = 0 := by
    intro x mem
    rw [all] at mem
    rcases List.mem_append.mp mem with m|m
    · exact ⟨(good x m).2.2.2,by simp [countFault,(good x m).1]⟩
    obtain rfl := List.mem_singleton.mp m
    simp [skipped,last,countFault,final]
  have same := h.full
  rw [significant,List.filter_eq_self.mpr (fun x mem => by simp [(plain x mem).1]),all,Page.full] at same
  have equal := List.append_inj_left same (by have := congrArg List.length same;simp at this;omega)
  subst ys
  have he := List.append_cancel_left same
  cases List.cons.inj he |>.1
  refine ⟨⟨h,ready,?_,?_⟩,stamps,l⟩
  · intro j lt
    simpa [Page.word,List.getElem?_eq_getElem lt] using (good _ (List.getElem_mem lt)).1
  · intro i
    have mem := List.mem_of_getElem? (h.site i)
    have v := perfect h.view plain rfl rfl _ (List.mem_map_of_mem mem)
    simpa [Layout.project] using v

theorem Clean.left (c : Clean p t) (i : Nat) :
    c.toAligned.left i = p.word (i-1) := by
  simp [Aligned.left,Aligned.missed,(c.clear i).1]
  rintro rfl;rfl

theorem Clean.before (c : Clean p t) (i : Nat) : c.toAligned.missed i = none := by
  simp [Aligned.missed,(c.clear i).1]

theorem terminal {xs : List U16} {ys ns ds l a n}
    (lex : Lex.Spells xs i l a n ys ns ds) :
    ∀ t, ys.getLast? = some t → t.fault = none := by
  induction lex with
  | eof ok =>
    intro t eq
    simp at eq
    subst t
    exact ok.fault
  | lf _ _ ih | space _ _ _ ih => exact ih
  | @token _ _ _ _ _ _ ts _ _ _ _ _ _ _ _ rest ih =>
    obtain ⟨vs,e,rfl,_⟩ := rest.endpoints
    simpa [List.getLast?_cons] using ih

end

/-! Segments split at written boundaries. The omitted line terminals
survive as strict inequalities between successive physical line numbers. -/

section

open Aeneas.Std katlang_kernel lexer Layout RustM2

variable {p : Page} {i j l : Nat} {xs ys : List Tok} {t : Tok}

def Segment (p : Page) (i l : Nat) (xs : List Tok) :=
  ∀ j t, xs[j]? = some t → observed (p.word (i+j)) = stamped l t

theorem Segment.nil : Segment p i l [] := by simp [Segment]

theorem Segment.cons (h : Segment p i l (t::xs)) :
    observed (p.word i) = stamped l t ∧ Segment p (i+1) l xs := by
  refine ⟨h 0 _ rfl,?_⟩
  intro j u atJ
  rw [Nat.add_right_comm,Nat.add_assoc]
  exact h (j+1) u (by simpa using atJ)

theorem Segment.append (h : Segment p i l (xs ++ ys)) :
    Segment p i l xs ∧ Segment p (i+xs.length) l ys := by
  constructor
  · intro j t get
    exact h j _ (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose,get])
  intro j t get
  rw [Nat.add_assoc]
  exact h (xs.length+j) _ (by simp [List.getElem?_append_right,get])

theorem shown {k s} (h : observed (p.word i) = stamped l ⟨k,s⟩) :
    (p.word i).kind = printed k ∧ (p.word i).span = s ∧ (p.word i).line.val = l :=
  ⟨congrArg Stamp.kind h,congrArg Stamp.span h,congrArg Stamp.line h⟩

theorem segment (before after : List Stamp)
    (h : p.words.map observed = before ++ xs.map (stamped l) ++ after) :
    Segment p before.length l xs := by
  intro j u get
  have someValue : (p.words.map observed)[before.length+j]? = some (stamped l u) := by
    have le := (List.getElem?_eq_some_iff.mp get).choose
    rw [h,List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using le),List.getElem?_map,get]; rfl
  rw [List.getElem?_map] at someValue
  obtain ⟨v,read,eq⟩ := Option.map_eq_some_iff.mp someValue
  simp [Page.word,read,eq]

def SingleLine (xs : List Tok) := ∀ t ∈ xs, t.kind ≠ .Line

theorem SingleLine.append (a : SingleLine xs) (b : SingleLine ys) :
    SingleLine (xs ++ ys) := by
  intro t h
  exact (List.mem_append.mp h).elim (a t) (b t)

theorem SingleLine.cons (a : SingleLine xs) (h : t.kind ≠ .Line) :
    SingleLine (t::xs) := by
  intro u mem
  rcases List.mem_cons.mp mem with rfl|e
  · exact h
  exact a u e

theorem SingleLine.stampOn (a : SingleLine xs) (l : Nat) (ys : List Tok) :
    stamp l (xs ++ ys) = xs.map (stamped l) ++ stamp l ys := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    have ne := a t (by simp)
    have tail : SingleLine xs := fun x mem => a x (List.mem_cons_of_mem _ mem)
    simp only [List.cons_append,stamp,List.map_cons,ih tail]

theorem leading (ss : List Span) (l : Nat) (xs : List Tok) :
    stamp l (lines ss ++ xs) = stamp (l+ss.length) xs := by
  induction ss generalizing l with
  | nil => rfl
  | cons s ss ih =>
    change stamp (l+1) (lines ss ++ xs) = _
    rw [ih,List.length_cons,Nat.add_right_comm l 1,Nat.add_assoc]

theorem leafLine {arg e} (h : Leaf arg xs e) : SingleLine xs := by
  induction h with
  | group _ ih =>
    exact SingleLine.cons (ih.append (by simp [SingleLine])) (by simp)
  | _ => simp [SingleLine]

theorem leafLength {arg e} (h : Leaf arg xs e) : 0 < xs.length := by
  cases h <;> simp

theorem headLine {ps} (h : Head xs ps) : SingleLine xs := by
  cases h with
  | nil => simp [SingleLine]
  | some h =>
    induction h with
    | one first => cases first <;> simp [SingleLine]
    | more first _ ih =>
      apply SingleLine.append _ (ih.cons (by simp))
      cases first <;> simp [SingleLine]

theorem argumentLine {a} (h : RustM2.Argument xs a) : SingleLine xs := by
  cases h with
  | one e => exact leafLine e
  | spread e _ => exact (leafLine e).append (by simp [SingleLine])

theorem argsLine {z args issue} (h : Args z xs args issue) : SingleLine xs := by
  have items {ts as'} (seq : Sep RustM2.Argument ts as') : SingleLine ts := by
    induction seq with
    | one item => exact argumentLine item
    | more item _ ih => exact (argumentLine item).append (ih.cons (by simp))
  cases h with
  | nil => simp [SingleLine]
  | some seq => exact items seq
  | trailing seq => exact (items seq).append (by simp [SingleLine])

end

/-! Complete old rows over the new parser's input. Leading, trailing
and intervening LF runs are allowed. The application cannot be part
of the declaration body's physical line. -/

section

open Aeneas.Std katlang_kernel lexer Layout RustM2

def definition (n l : Span) (ps : List Tok) (r eq : Span) (bs : List Tok) :=
  [Tok.mk .Name n,⟨.Open,l⟩] ++ ps ++ [⟨.Close,r⟩,⟨.Equal,eq⟩] ++ bs

def invocation (c o : Span) (args : List Tok) (z : Span) :=
  [Tok.mk .Name c,⟨.Open,o⟩] ++ args ++ [⟨.Close,z⟩]

inductive Script (p : Page) : Parsed → Prop where
  | literal {l ts v s} :
    Leaf false ts ⟨.Literal v,s⟩ → p.words.map observed = ts.map (stamped l) →
    Script p ⟨.Literal v,none⟩
  | use {first second n l r eq c o z ps bs args issue}
      (parameters : Vec syntax.Parameter) (body : syntax.Expression)
      (arguments : Vec syntax.Argument) :
    Head ps parameters.val → Leaf false bs body → Args z args arguments.val issue →
    first < second →
    p.words.map observed = (definition n l ps r eq bs).map (stamped first) ++
      (invocation c o args z).map (stamped second) →
    Script p ⟨.Application ⟨n,parameters,body,c,extent c z,arguments⟩,issue⟩

private theorem trailing (ss : List Span) (l : Nat) :
    stamp l (lines ss) = [] := by simpa [stamp] using leading ss l []

theorem script {p : Page} {ts a} (rows : Rows ts a) (stream : p.words.map observed = stamp 1 ts) :
    Script p a := by
  cases rows with
  | @literal before after ts v s e =>
    apply Script.literal (l := 1+before.length) e
    rw [stream,List.append_assoc,leading,(leafLine e).stampOn,trailing,List.append_nil]
  | @call before after between n l r eq lf c o z ps bs args issue parameters body actual head leaf items =>
    let first := 1+before.length
    let second := first+1+between.length
    apply Script.use (first := first) (second := second) parameters body actual head leaf items (by
      unfold second;omega)
    let d := definition n l ps r eq bs
    let u := invocation c o args z
    have dline : SingleLine d := SingleLine.append
      (SingleLine.append (SingleLine.append (by simp [SingleLine]) (headLine head))
        (by simp [SingleLine])) (leafLine leaf)
    have uline : SingleLine u := SingleLine.append
      (SingleLine.append (by simp [SingleLine]) (argsLine items)) (by simp [SingleLine])
    have regroup : p.words.map observed =
        stamp 1 (lines before ++ (d ++ (⟨.Line,lf⟩ :: (lines between ++ (u ++ lines after))))) := by
      simpa only [d,u,definition,invocation,List.append_assoc,List.cons_append,List.nil_append] using stream
    rw [regroup,leading,dline.stampOn]
    change d.map (stamped first) ++ stamp (first+1) (lines between ++ (u ++ lines after)) = _
    rw [leading,uline.stampOn,trailing,List.append_nil]

theorem prepared {text : Text} {a : Parsed} (h : Input text a) (cap : Usize) (profile : reader.Profile) :
    ∃ (p : Page) (t : layout.Tape) (o : recovery.Owed) (s : parser.Stack)
        (n : diagnostics.Notices) (numbers : Vec decimal.Magnitude),
      parser.parse text cap profile =
        parser.Parser.complete (Machine.root (Recovery.initial t n profile o) numbers s) text 0#usize ∧
      Clean p t ∧ Script p a ∧ p.words.length ≤ text.val.length ∧ Recovery.Matches o [] ∧
      Machine.Pending s [Machine.start] ∧ Retains n [] (min cap.val 1000) ∧ numbers.val = [] := by
  obtain ⟨ts,result,_,rows,run,items,none,hist⟩ := tokenized h cap
  obtain ⟨r,ds,lex,ok,_,_⟩ := Lex.tokenize text cap
  rw [run] at lex
  simp at lex
  subst r
  have small : text.val.length ≤ 2097152 := h.length.trans (by decide)
  rw [Lex.Document,ite_eq_left small] at ok
  obtain ⟨t,p,o,s,boot,same,size,_,_,⟨view,ready⟩,match',stack⟩ := Machine.bootstrap run ok profile
  rw [←same] at items
  obtain ⟨page,stream,_⟩ := clean view ready (by rw [same];exact terminal ok) items
  exact ⟨p,t,o,s,_,_,boot,page,script rows stream,size,match',stack,hist,none⟩

end

end RustM3.Fragment
