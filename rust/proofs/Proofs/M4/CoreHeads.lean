import Proofs.M4.HeadLists
import Relations.M4.CoreHeads

/-! Simultaneous construction of the M3 raw-to-core relation and the
core view of the produced graph. No list of core patterns is an input.
The only premise on head values concerns the data type in KatLang.lean. -/

namespace RustM4.Heads

open Aeneas.Std katlang_kernel RustM3 Words

variable {r : lower.Region} {t : Slice U16} {d : raw.Document} {g : graph.Graph}

theorem Integer.unique {n : graph.Number} {a b : Int}
    (l : Integer n a) (h : Integer n b) : a = b := by
  obtain ⟨s,c,q,u,ok,rec₁,eq,rfl⟩ := l
  obtain ⟨t',k,v,w,yes,rec₂,eq',rfl⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := (stored_injective ok yes rec₁ rec₂).mp rfl
  have pos : 0 < (10 : Nat)^6176 := pow_pos (by decide) _
  have : u = w := Nat.eq_of_mul_eq_mul_right pos (eq.symm.trans eq')
  rw [this]

private theorem strings {s : source.Span} {n : graph.Name} (ok : exactString t s)
    (word : Spells g.names n (SourceWord t s)) (d : raw.Document) :
    ∃ spelling, Clauses.AtName (input t d) s spelling ∧ readsText g n spelling := by
  obtain ⟨⟨a,b⟩,v,text⟩ := ok
  exact ⟨v,⟨a,b,text⟩,by simpa only [readsText,SourceWord,text] using word⟩

private theorem integer {i : lexer.NumberId} {s : Bool} {n : graph.Number}
    {m : decimal.Magnitude} (found : d.numbers.val[i.val]? = some m)
    (range : Representable m.coefficient.val m.quantum.val)
    (record : FiniteRecord s m.coefficient.val m.quantum.val n)
    (exactly : integral d i.val) (t : Slice U16) :
    ∃ u : Nat, Clauses.AtNumber (input t d) i.val u ∧
      Integer n (if s then -(u : Int) else u) := by
  obtain ⟨a,get,k,eq⟩ := exactly
  cases Option.some.inj (found.symm.trans get)
  rw [Nat.mul_comm _ k] at eq
  exact ⟨k,⟨_,_,by simp [input,found,Lex.value],eq⟩,s,_,_,k,range,record,eq,rfl⟩

theorem atList (all : Installed r t d g) {id : raw.Patterns} {j : graph.Patterns}
    {ps : List Syntax.Pattern} (read : Storage.Reads d.tree (.level id) (.patterns ps))
    (position : j.val = r.patterns.val + id.val) :
    ∃ v xs, g.patterns.val[j.val]? = some v ∧
      Storage.Reads d.tree (.patterns xs) (.patterns ps) ∧ Placed r t d g.names j 0 xs v.val := by
  cases read with
  | level get rest =>
    obtain ⟨i,v,pos,found,q⟩ := all _ _ get
    cases UScalar.eq_of_val_eq (position.trans pos.symm)
    exact ⟨v,_,found,rest,q⟩

theorem agree (all : Installed r t d g) (ps : List Syntax.Pattern)
    {raws vals j off} (read : Storage.Reads d.tree (.patterns raws) (.patterns ps))
    (placed : Placed r t d g.names j off raws vals) (domain : complete t d ps) :
    ∃ cs, Clauses.Matches (input t d) ps cs ∧ Decodes g vals cs := by
  generalize size : sizeOf ps = n
  induction n using Nat.strong_induction_on generalizing ps raws vals j off with
  | ind n ih =>
    have recur : ∀ (qs : List Syntax.Pattern), sizeOf qs < sizeOf ps →
        ∀ {xs ys k pos}, Storage.Reads d.tree (.patterns xs) (.patterns qs) →
          Placed r t d g.names k pos xs ys → complete t d qs →
          ∃ cs, Clauses.Matches (input t d) qs cs ∧ Decodes g ys cs := by
      intro qs lt xs ys k pos read' written valid
      exact ih _ (lt.trans_eq size) qs read' written valid rfl
    cases read with
    | patterns_nil =>
      cases placed
      exact ⟨[],.nil,.nil⟩
    | @patterns_cons p xs q qs first more =>
      cases placed with
      | cons _ atom other =>
        rw [complete] at domain
        obtain ⟨ready,tail⟩ := domain
        obtain ⟨cs,valid,held⟩ := recur qs (by simp) more other tail
        cases first with
        | @bind b =>
          obtain ⟨n,word,rfl⟩ := atom
          rcases b with ⟨nm,kind⟩
          cases kind with
          | Fixed =>
            simp only [Storage.binding,comparable] at ready ⊢
            obtain ⟨s,spelling,onGraph⟩ := strings (g := g) ready word d
            refine ⟨.bind s false::cs,.fixed spelling valid,?_⟩
            exact .bind rfl rfl rfl onGraph held
          | Collect a =>
            simp only [Storage.binding,comparable] at ready ⊢
            obtain ⟨s,spelling,onGraph⟩ := strings (g := g) ready word d
            refine ⟨.bind s true::cs,.collect spelling valid,?_⟩
            exact .bind rfl rfl rfl onGraph held
          | Meta => simp [Storage.binding,comparable] at ready
        | hole => simp [comparable] at ready
        | @number_pattern i neg s =>
          obtain ⟨m,n,get,bounds,record,rfl⟩ := atom
          obtain ⟨k,value,stored⟩ := integer get bounds record (by simpa [comparable] using ready) t
          exact ⟨_,.integer value valid,.integer rfl stored held⟩
        | string_pattern =>
          obtain ⟨n,word,rfl⟩ := atom
          obtain ⟨s,spelling,onGraph⟩ := strings (g := g) (by simpa [comparable] using ready) word d
          exact ⟨_,.string spelling valid,.string rfl onGraph held⟩
        | bool_pattern =>
          simp only [Corresponds] at atom
          subst_vars
          exact ⟨_,.boolean valid,.bool rfl held⟩
        | @seq_pattern _ inner _ sub =>
          obtain ⟨k,pos,rfl⟩ := atom
          obtain ⟨v,atHead,found,child,contents⟩ := atList all sub pos
          obtain ⟨bs,shaped,stored⟩ := recur inner (by simp;omega) child contents (by simpa [comparable] using ready)
          exact ⟨_,.seq shaped valid,.seq rfl found stored held⟩
        | @list_pattern _ inner _ sub =>
          obtain ⟨k,pos,rfl⟩ := atom
          obtain ⟨v,atHead,found,child,contents⟩ := atList all sub pos
          obtain ⟨bs,shaped,stored⟩ := recur inner (by simp;omega) child contents (by simpa [comparable] using ready)
          exact ⟨_,.list shaped valid,.list rfl found stored held⟩

theorem project (all : Installed r t d g) {id : raw.Patterns} {j : graph.Patterns}
    {ps : List Syntax.Pattern} (read : Storage.Reads d.tree (.level id) (.patterns ps))
    (position : j.val = r.patterns.val + id.val) (domain : complete t d ps) :
    ∃ v cs, g.patterns.val[j.val]? = some v ∧
      Clauses.Matches (input t d) ps cs ∧ Decodes g v.val cs := by
  obtain ⟨v,_,found,items,placed⟩ := atList all read position
  obtain ⟨cs,valid,decoded⟩ := agree all ps items placed domain
  exact ⟨v,cs,found,valid,decoded⟩

end RustM4.Heads
