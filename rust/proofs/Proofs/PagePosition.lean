import Relations.Position
import Proofs.Unbroken
import Proofs.Coordinates

/-! The actual scanner positions tokens by the prefix before their first unit. The complete token stream includes rejected text and every lexical diagnostic has a justified location. -/

namespace RustM3.Location

open Aeneas.Std katlang_kernel RustM2 lexer RustM3.Lex

variable {xs : List U16} {i j k l c n : Nat} {t : Token} {ts : List Token}
  {ds : List diagnostics.Diagnostic} {ns : List (Nat × Nat)}

theorem move {u} (h : xs[i]? = some u) :
    atOffset xs (i+1) = RustM2.advance (atOffset xs i) u := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  unfold atOffset
  rw [List.take_succ_eq_append_getElem lt,List.foldl_append]
  rfl

theorem across (line : Straight xs i j) (start : atOffset xs i = (l,c)) (fin : j ≤ xs.length)
    (left : i ≤ k) (right : k ≤ j) :
    atOffset xs k = (l,c + (k-i)) := by
  induction k, left using Nat.le_induction with
  | base => simp [start]
  | succ k le ih =>
    have inside : k < xs.length := by omega
    have read := List.getElem?_eq_getElem inside
    obtain ⟨lf,cr⟩ := line k _ le (by omega) read
    rw [move read,ih (by omega)]
    simp [RustM2.advance,lf,cr]
    omega

theorem page (s : Spells xs i l c n ts ns ds) (start : atOffset xs i = (l,c)) :
    OnPage xs ts ∧ (∀ t ∈ ts, i ≤ t.span.start.val) := by
  induction s with
  | @eof l c n t ok =>
    have stop : t.span.end.val = xs.length := ok.stop
    have beginHere := ok.start
    have valid : Within xs t := by
      refine ⟨by omega,by omega,?_⟩
      intro k left right
      have eq : k = xs.length := by omega
      simp [eq,start,ok.start,ok.line,ok.column]
    simp [OnPage,valid,ok.start]
  | @lf i l c n ts ns ds get _ ih =>
    have next : atOffset xs (i+1) = (l+1,1) := by
      simp [move get,start,RustM2.advance]
    obtain ⟨a,b⟩ := ih next
    exact ⟨a,fun e h => (Nat.le_succ i).trans (b e h)⟩
  | @space i l c n u ts ns ds get hor _ ih =>
    have nonLF : u.val ≠ 10 := by simp [horizontal] at hor;omega
    have next : atOffset xs (i+1) = (l,if u.val = 13 then c else c+1) := by
      simp [move get,start,RustM2.advance,nonLF]
      split <;> rfl
    obtain ⟨a,b⟩ := ih next
    exact ⟨a,fun e h => (Nat.le_succ i).trans (b e h)⟩
  | @token i l c n u t ts ns ds get lf white ok pos bound _ ih =>
    have inside : Straight xs i t.span.end.val :=
      ok.stop.symm ▸ straight_piece get lf white n
    have startHere := ok.start
    have near : Within xs t := by
      refine ⟨by omega,bound,?_⟩
      intro k left right
      rw [ok.line,ok.column,startHere]
      exact across inside start bound (by omega) right
    obtain ⟨⟨a,b⟩,after⟩ := ih (across inside start bound pos.le le_rfl)
    refine ⟨⟨?_,List.pairwise_cons.mpr ⟨after,b⟩⟩,?_⟩
    · simpa only [List.forall_mem_cons] using And.intro near a
    intro e mem
    rcases List.mem_cons.mp mem with rfl|em
    · exact startHere.ge
    exact pos.le.trans (after e em)

theorem source_positions : Coordinates := by
  intro text i size bound
  exact RustM2.source_positions text i size bound

theorem document_page {text ts ns ds} (h : Document text ts ns ds) : OnPage text.val ts := by
  unfold Document at h
  split at h
  · exact (page h rfl).1
  simp [OnPage,h.1]

theorem aligned : AlignedText := by
  intro text cap
  obtain ⟨l,_,run,doc,_⟩ := RustM3.Lex.tokenize text cap
  exact ⟨l,run,document_page doc⟩

theorem in_tail {s : Option source.Span} (ok : Supplied ts s) : Supplied (t :: ts) s := by
  cases s with
  | none => exact True.intro
  | some a =>
    rcases ok with ⟨ord,⟨v,hv,m⟩,w,hw,q⟩
    exact ⟨ord,⟨v,.tail _ hv,m⟩,w,.tail _ hw,q⟩

theorem stored (s : Spells xs i l c n ts ns ds) :
    ∀ d ∈ ds, Supplied ts d.location := by
  induction s with
  | eof => simp
  | lf _ _ ih | space _ _ _ ih => exact ih
  | @token i l c n u t ts ns ds _ _ _ ok pos _ _ ih =>
    intro d mem
    rcases List.mem_append.mp mem with item|later
    · have h : d.location = some t.span := by
        cases f : t.fault <;> simp [issues,f] at item
        subst d
        rfl
      have le : t.span.start.val ≤ t.span.end.val := by rw [ok.start];exact pos.le
      rw [h]
      exact ⟨le,⟨t,.head _,le_rfl,le⟩,t,.head _,le,le_rfl⟩
    exact in_tail (ih d later)

theorem lexical : Lexical := by
  intro text cap
  obtain ⟨l,ds,run,doc,sink,_⟩ := RustM3.Lex.tokenize text cap
  refine ⟨l,run,document_page doc,?_⟩
  intro d mem
  rw [sink.stored] at mem
  have item := List.mem_of_mem_take mem
  unfold Document at doc
  split at doc
  · exact stored doc d item
  simp [doc.2.2] at item
  subst d
  exact True.intro

end RustM3.Location
