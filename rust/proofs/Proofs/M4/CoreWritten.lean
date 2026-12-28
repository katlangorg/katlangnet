import Proofs.M4.CoreSame
import Proofs.M4.CoreTokens
import Relations.M4.WrittenInventory

/-! Two written expressions are one expression when their written forms are
equal and their blocks are wired alike. This file reads that comparison one
constructor at a time. -/

namespace RustM4.CoreTree

open KatLang

/-- One written expression at two places. -/
def Agree (a b : Expr) : Prop :=
  a.writtenTargetView = b.writtenTargetView ∧
    blocksWiredAlike a.writtenBlocks b.writtenBlocks = true

/-- One written block at two places. -/
def Alike (a b : Algorithm) : Prop :=
  (Expr.algorithmExpr a).writtenTargetView = (Expr.algorithmExpr b).writtenTargetView ∧
    sameBlockWiring a b = true

theorem wired_append {us bs cs ds : List Algorithm} (h : us.length = bs.length) :
    blocksWiredAlike (us ++ cs) (bs ++ ds) = (blocksWiredAlike us bs && blocksWiredAlike cs ds) := by
  induction us generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [blocksWiredAlike]
    | cons => cases h
  | cons a us ih =>
    cases bs with
    | nil => cases h
    | cons b bs => simp [blocksWiredAlike,ih (Nat.succ.inj h),Bool.and_assoc]

/-! The written form keeps the number of blocks. -/

def Counted : Item → Prop
  | .expr e => e.writtenTargetView.writtenBlocks.length = e.writtenBlocks.length
  | .rows es => ∀ e ∈ es, e.writtenTargetView.writtenBlocks.length = e.writtenBlocks.length
  | _ => True

theorem seen_rows {es : List Expr}
    (h : ∀ e ∈ es, e.writtenTargetView.writtenBlocks.length = e.writtenBlocks.length) :
    ((es.map Expr.writtenTargetView).flatMap Expr.writtenBlocks).length =
      (es.flatMap Expr.writtenBlocks).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append]
    rw [h e List.mem_cons_self,ih fun x mem => h x (List.mem_cons_of_mem _ mem)]

theorem seen_links {ls : List ComparisonLink}
    (h : ∀ l ∈ ls, l.operand.writtenTargetView.writtenBlocks.length = l.operand.writtenBlocks.length) :
    ((ls.map fun l => { l with operand := l.operand.writtenTargetView }).flatMap
      fun l => l.operand.writtenBlocks).length = (ls.flatMap fun l => l.operand.writtenBlocks).length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append]
    rw [h l List.mem_cons_self,ih fun x mem => h x (List.mem_cons_of_mem _ mem)]

theorem blocks_rows (es : List Expr) :
    (es.attach.flatMap fun ⟨e,_⟩ => e.writtenBlocks) = es.flatMap Expr.writtenBlocks :=
  attached es Expr.writtenBlocks

theorem blocks_links (ls : List ComparisonLink) :
    (ls.attach.flatMap fun ⟨l,_⟩ => l.operand.writtenBlocks) =
      ls.flatMap fun l => l.operand.writtenBlocks :=
  attached ls fun l => l.operand.writtenBlocks

theorem counted (x : Item) : Counted x := by
  induction x using grow with
  | step x ih =>
    cases x with
    | body | level | leaf => trivial
    | rows es => exact rows_parts ih
    | expr e =>
      have h := expr_parts ih
      rw [Counted]
      cases e with
      | param | num | stringLiteral | boolLiteral | resolve | emptySequence =>
        simp [Expr.writtenTargetView,Expr.writtenBlocks]
      | algorithmExpr a =>
        cases a <;> simp only [Expr.writtenTargetView,Expr.writtenBlocks,List.length_cons]
      | unary o e | sequenceSpread e =>
        simpa [Expr.writtenTargetView,Expr.writtenBlocks,Counted] using h _ List.mem_cons_self
      | listLiteral es | capture es =>
        simp only [Expr.writtenTargetView,Expr.writtenBlocks,blocks_rows]
        exact seen_rows (h (.rows es) List.mem_cons_self)
      | binary o a b =>
        have one := h (.expr a) (by simp [terms])
        have two := h (.expr b) (by simp [terms])
        simp only [Counted] at one two
        simp only [Expr.writtenTargetView,Expr.writtenBlocks,List.length_append,one,two]
      | comparison e ls =>
        have one := h (.expr e) (by simp [terms])
        have two : ∀ l ∈ ls, l.operand.writtenTargetView.writtenBlocks.length =
            l.operand.writtenBlocks.length := fun l mem =>
          h (.expr l.operand) (by simp only [terms,List.mem_cons,List.mem_map]; exact .inr ⟨l,mem,rfl⟩)
        simp only [Counted] at one
        simp only [Expr.writtenTargetView,Expr.writtenBlocks,blocks_links,List.length_append,one,
          seen_links two]
      | index e es | call e es =>
        have one := h (.expr e) (by simp [terms])
        have two := h (.rows es) (by simp [terms])
        simp only [Counted] at one
        simp only [Expr.writtenTargetView,Expr.writtenBlocks,blocks_rows,List.length_append,one,
          seen_rows two]
      | dotMember t n f args =>
        have one := h (.expr t) (by simp [terms])
        have two := h (.expr f) (by simp [terms])
        simp only [Counted] at one two
        cases args with
        | none => simp only [Expr.writtenTargetView,Expr.writtenBlocks,List.length_append,one,two]
        | some es =>
          simp only [Expr.writtenTargetView,Expr.writtenBlocks,blocks_rows,List.length_append,one,two,
            seen_rows (h (.rows es) (by simp [terms]))]

theorem same_count {a b : Expr} (h : a.writtenTargetView = b.writtenTargetView) :
    a.writtenBlocks.length = b.writtenBlocks.length := by
  have one : _ = _ := counted (.expr a)
  have two : _ = _ := counted (.expr b)
  rw [←one,←two,h]

theorem agree_append {a b : Expr} {xs ys : List Algorithm}
    (h : a.writtenTargetView = b.writtenTargetView) :
    blocksWiredAlike (a.writtenBlocks ++ xs) (b.writtenBlocks ++ ys) = true ↔
      blocksWiredAlike a.writtenBlocks b.writtenBlocks = true ∧ blocksWiredAlike xs ys = true := by
  rw [wired_append (same_count h),Bool.and_eq_true]

theorem agree_rows {us bs : List Expr} :
    (us.map Expr.writtenTargetView = bs.map Expr.writtenTargetView ∧
      blocksWiredAlike (us.flatMap Expr.writtenBlocks) (bs.flatMap Expr.writtenBlocks) = true) ↔
      List.Forall₂ Agree us bs := by
  induction us generalizing bs with
  | nil =>
    cases bs with
    | nil => simp [blocksWiredAlike]
    | cons => simp
  | cons a us ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      rw [List.forall₂_cons,←ih]
      simp only [List.map_cons,List.cons.injEq,List.flatMap_cons,Agree]
      constructor
      · rintro ⟨⟨one,two⟩,three⟩
        obtain ⟨p,q⟩ := (agree_append one).mp three
        exact ⟨⟨one,p⟩,two,q⟩
      · rintro ⟨⟨one,p⟩,two,q⟩
        exact ⟨⟨one,two⟩,(agree_append one).mpr ⟨p,q⟩⟩

/-- One link of a comparison chain at two places. -/
def Linking (l m : ComparisonLink) : Prop := l.op = m.op ∧ Agree l.operand m.operand

theorem agree_links {ls ms : List ComparisonLink} :
    ((ls.map fun l => { l with operand := l.operand.writtenTargetView }) =
        (ms.map fun l => { l with operand := l.operand.writtenTargetView }) ∧
      blocksWiredAlike (ls.flatMap fun l => l.operand.writtenBlocks)
        (ms.flatMap fun l => l.operand.writtenBlocks) = true) ↔ List.Forall₂ Linking ls ms := by
  induction ls generalizing ms with
  | nil =>
    cases ms with
    | nil => simp [blocksWiredAlike]
    | cons => simp
  | cons l ls ih =>
    cases ms with
    | nil => simp
    | cons m ms =>
      rw [List.forall₂_cons,←ih]
      simp only [List.map_cons,List.cons.injEq,List.flatMap_cons,Linking,Agree,
        ComparisonLink.mk.injEq]
      constructor
      · rintro ⟨⟨⟨zero,one⟩,two⟩,three⟩
        obtain ⟨p,q⟩ := (agree_append one).mp three
        exact ⟨⟨zero,one,p⟩,two,q⟩
      · rintro ⟨⟨zero,one,p⟩,two,q⟩
        exact ⟨⟨⟨zero,one⟩,two⟩,(agree_append one).mpr ⟨p,q⟩⟩

/-! The written form keeps the outermost constructor. -/

theorem view_shape (e : Expr) : e.writtenTargetView.ctorIdx = e.ctorIdx := by
  cases e with
  | algorithmExpr a => cases a <;> simp only [Expr.writtenTargetView] <;> rfl
  | dotMember t n f args => cases args <;> simp only [Expr.writtenTargetView] <;> rfl
  | param | num | stringLiteral | boolLiteral | resolve | emptySequence =>
    simp only [Expr.writtenTargetView]
  | _ => simp only [Expr.writtenTargetView]; rfl

theorem Agree.shape {a b : Expr} (h : Agree a b) : a.ctorIdx = b.ctorIdx := by
  rw [←view_shape a,h.1,view_shape]

/-! One lemma for each constructor on the left. -/

theorem agree_param {n : Ident} {x : Expr} : Agree (.param n) x ↔ x = .param n := by
  constructor
  · intro h
    have same := h.shape
    cases x with
    | param m =>
      have eq := h.1
      simp only [Expr.writtenTargetView] at eq
      exact eq.symm
    | _ => cases same
  · rintro rfl
    exact ⟨rfl,by simp [Expr.writtenBlocks,blocksWiredAlike]⟩

theorem agree_num {n : Int} {x : Expr} : Agree (.num n) x ↔ x = .num n := by
  constructor
  · intro h
    have same := h.shape
    cases x with
    | num m =>
      have eq := h.1
      simp only [Expr.writtenTargetView] at eq
      exact eq.symm
    | _ => cases same
  · rintro rfl
    exact ⟨rfl,by simp [Expr.writtenBlocks,blocksWiredAlike]⟩

theorem agree_string {n : String} {x : Expr} : Agree (.stringLiteral n) x ↔ x = .stringLiteral n := by
  constructor
  · intro h
    have same := h.shape
    cases x with
    | stringLiteral m =>
      have eq := h.1
      simp only [Expr.writtenTargetView] at eq
      exact eq.symm
    | _ => cases same
  · rintro rfl
    exact ⟨rfl,by simp [Expr.writtenBlocks,blocksWiredAlike]⟩

theorem agree_bool {n : Bool} {x : Expr} : Agree (.boolLiteral n) x ↔ x = .boolLiteral n := by
  constructor
  · intro h
    have same := h.shape
    cases x with
    | boolLiteral m =>
      have eq := h.1
      simp only [Expr.writtenTargetView] at eq
      exact eq.symm
    | _ => cases same
  · rintro rfl
    exact ⟨rfl,by simp [Expr.writtenBlocks,blocksWiredAlike]⟩

theorem agree_resolve {n : Ident} {x : Expr} : Agree (.resolve n) x ↔ x = .resolve n := by
  constructor
  · intro h
    have same := h.shape
    cases x with
    | resolve m =>
      have eq := h.1
      simp only [Expr.writtenTargetView] at eq
      exact eq.symm
    | _ => cases same
  · rintro rfl
    exact ⟨rfl,by simp [Expr.writtenBlocks,blocksWiredAlike]⟩

theorem agree_empty {x : Expr} : Agree .emptySequence x ↔ x = .emptySequence := by
  constructor
  · intro h
    have same := h.shape
    cases x with
    | emptySequence => rfl
    | _ => cases same
  · rintro rfl
    exact ⟨rfl,by simp [Expr.writtenBlocks,blocksWiredAlike]⟩

theorem agree_block {a : Algorithm} {x : Expr} :
    Agree (.algorithmExpr a) x ↔ ∃ b, x = .algorithmExpr b ∧ Alike a b := by
  constructor
  · intro h
    have same := h.shape
    obtain ⟨one,two⟩ := h
    cases x with
    | algorithmExpr b =>
      refine ⟨b,rfl,one,?_⟩
      simpa [Expr.writtenBlocks,blocksWiredAlike] using two
    | _ => cases same
  · rintro ⟨b,rfl,one,two⟩
    exact ⟨one,by simp [Expr.writtenBlocks,blocksWiredAlike,two]⟩

theorem agree_unary {o : UnaryOp} {a x : Expr} :
    Agree (.unary o a) x ↔ ∃ b, x = .unary o b ∧ Agree a b := by
  constructor
  · intro h
    have same := h.shape
    obtain ⟨one,two⟩ := h
    cases x with
    | unary p b =>
      simp only [Expr.writtenTargetView,Expr.unary.injEq] at one
      simp only [Expr.writtenBlocks] at two
      exact ⟨b,by rw [one.1],one.2,two⟩
    | _ => cases same
  · rintro ⟨b,rfl,one,two⟩
    exact ⟨by simp only [Expr.writtenTargetView,one],by simpa only [Expr.writtenBlocks] using two⟩

theorem agree_spread {a x : Expr} :
    Agree (.sequenceSpread a) x ↔ ∃ b, x = .sequenceSpread b ∧ Agree a b := by
  constructor
  · intro h
    have same := h.shape
    obtain ⟨one,two⟩ := h
    cases x with
    | sequenceSpread b =>
      simp only [Expr.writtenTargetView,Expr.sequenceSpread.injEq] at one
      simp only [Expr.writtenBlocks] at two
      exact ⟨b,rfl,one,two⟩
    | _ => cases same
  · rintro ⟨b,rfl,one,two⟩
    exact ⟨by simp only [Expr.writtenTargetView,one],by simpa only [Expr.writtenBlocks] using two⟩

theorem agree_binary {o : BinaryOp} {a b x : Expr} :
    Agree (.binary o a b) x ↔ ∃ c d, x = .binary o c d ∧ Agree a c ∧ Agree b d := by
  constructor
  · intro h
    have same := h.shape
    obtain ⟨one,two⟩ := h
    cases x with
    | binary p c d =>
      simp only [Expr.writtenTargetView,Expr.binary.injEq] at one
      simp only [Expr.writtenBlocks] at two
      obtain ⟨rfl,left,right⟩ := one
      obtain ⟨p,q⟩ := (agree_append left).mp two
      exact ⟨c,d,rfl,⟨left,p⟩,right,q⟩
    | _ => cases same
  · rintro ⟨c,d,rfl,⟨one,p⟩,two,q⟩
    exact ⟨by simp only [Expr.writtenTargetView,one,two],
      by simp only [Expr.writtenBlocks]; exact (agree_append one).mpr ⟨p,q⟩⟩

theorem agree_comparison {a x : Expr} {ls : List ComparisonLink} :
    Agree (.comparison a ls) x ↔ ∃ c ms, x = .comparison c ms ∧ Agree a c ∧ List.Forall₂ Linking ls ms := by
  constructor
  · intro h
    have same := h.shape
    obtain ⟨one,two⟩ := h
    cases x with
    | comparison c ms =>
      simp only [Expr.writtenTargetView,Expr.comparison.injEq] at one
      simp only [Expr.writtenBlocks,blocks_links] at two
      obtain ⟨p,q⟩ := (agree_append one.1).mp two
      exact ⟨c,ms,rfl,⟨one.1,p⟩,agree_links.mp ⟨one.2,q⟩⟩
    | _ => cases same
  · rintro ⟨c,ms,rfl,⟨one,p⟩,rest⟩
    obtain ⟨two,q⟩ := agree_links.mpr rest
    exact ⟨by simp only [Expr.writtenTargetView,one,two],
      by simp only [Expr.writtenBlocks,blocks_links]; exact (agree_append one).mpr ⟨p,q⟩⟩

theorem agree_index {a x : Expr} {es : List Expr} :
    Agree (.index a es) x ↔ ∃ c fs, x = .index c fs ∧ Agree a c ∧ List.Forall₂ Agree es fs := by
  constructor
  · intro h
    have same := h.shape
    obtain ⟨one,two⟩ := h
    cases x with
    | index c fs =>
      simp only [Expr.writtenTargetView,Expr.index.injEq] at one
      simp only [Expr.writtenBlocks,blocks_rows] at two
      obtain ⟨p,q⟩ := (agree_append one.1).mp two
      exact ⟨c,fs,rfl,⟨one.1,p⟩,agree_rows.mp ⟨one.2,q⟩⟩
    | _ => cases same
  · rintro ⟨c,fs,rfl,⟨one,p⟩,rest⟩
    obtain ⟨two,q⟩ := agree_rows.mpr rest
    exact ⟨by simp only [Expr.writtenTargetView,one,two],
      by simp only [Expr.writtenBlocks,blocks_rows]; exact (agree_append one).mpr ⟨p,q⟩⟩

theorem agree_call {a x : Expr} {es : List Expr} :
    Agree (.call a es) x ↔ ∃ c fs, x = .call c fs ∧ Agree a c ∧ List.Forall₂ Agree es fs := by
  constructor
  · intro h
    have same := h.shape
    obtain ⟨one,two⟩ := h
    cases x with
    | call c fs =>
      simp only [Expr.writtenTargetView,Expr.call.injEq] at one
      simp only [Expr.writtenBlocks,blocks_rows] at two
      obtain ⟨p,q⟩ := (agree_append one.1).mp two
      exact ⟨c,fs,rfl,⟨one.1,p⟩,agree_rows.mp ⟨one.2,q⟩⟩
    | _ => cases same
  · rintro ⟨c,fs,rfl,⟨one,p⟩,rest⟩
    obtain ⟨two,q⟩ := agree_rows.mpr rest
    exact ⟨by simp only [Expr.writtenTargetView,one,two],
      by simp only [Expr.writtenBlocks,blocks_rows]; exact (agree_append one).mpr ⟨p,q⟩⟩

theorem agree_list {es : List Expr} {x : Expr} :
    Agree (.listLiteral es) x ↔ ∃ fs, x = .listLiteral fs ∧ List.Forall₂ Agree es fs := by
  constructor
  · intro h
    have same := h.shape
    obtain ⟨one,two⟩ := h
    cases x with
    | listLiteral fs =>
      simp only [Expr.writtenTargetView,Expr.listLiteral.injEq] at one
      simp only [Expr.writtenBlocks,blocks_rows] at two
      exact ⟨fs,rfl,agree_rows.mp ⟨one,two⟩⟩
    | _ => cases same
  · rintro ⟨fs,rfl,rest⟩
    obtain ⟨two,q⟩ := agree_rows.mpr rest
    exact ⟨by simp only [Expr.writtenTargetView,two],
      by simp only [Expr.writtenBlocks,blocks_rows]; exact q⟩

theorem agree_capture {es : List Expr} {x : Expr} :
    Agree (.capture es) x ↔ ∃ fs, x = .capture fs ∧ List.Forall₂ Agree es fs := by
  constructor
  · intro h
    have same := h.shape
    obtain ⟨one,two⟩ := h
    cases x with
    | capture fs =>
      simp only [Expr.writtenTargetView,Expr.capture.injEq] at one
      simp only [Expr.writtenBlocks,blocks_rows] at two
      exact ⟨fs,rfl,agree_rows.mp ⟨one,two⟩⟩
    | _ => cases same
  · rintro ⟨fs,rfl,rest⟩
    obtain ⟨two,q⟩ := agree_rows.mpr rest
    exact ⟨by simp only [Expr.writtenTargetView,two],
      by simp only [Expr.writtenBlocks,blocks_rows]; exact q⟩

theorem agree_dot {a f x : Expr} {n : Ident} {args : Option (List Expr)} :
    Agree (.dotMember a n f args) x ↔ ∃ c h fs, x = .dotMember c n h fs ∧ Agree a c ∧ Agree f h ∧
      Option.Rel (List.Forall₂ Agree) args fs := by
  constructor
  · intro h
    have same := h.shape
    obtain ⟨one,two⟩ := h
    cases x with
    | dotMember c m h fs =>
      cases args with
      | none =>
        cases fs with
        | some =>
          simp only [Expr.writtenTargetView,Expr.dotMember.injEq] at one
          cases one.2.2.2
        | none =>
          simp only [Expr.writtenTargetView,Expr.dotMember.injEq,and_true] at one
          obtain ⟨left,rfl,mid⟩ := one
          simp only [Expr.writtenBlocks,List.append_nil] at two
          obtain ⟨p,q⟩ := (agree_append left).mp two
          exact ⟨c,h,none,rfl,⟨left,p⟩,⟨mid,q⟩,.none⟩
      | some es =>
        cases fs with
        | none =>
          simp only [Expr.writtenTargetView,Expr.dotMember.injEq] at one
          cases one.2.2.2
        | some fs =>
          simp only [Expr.writtenTargetView,Expr.dotMember.injEq] at one
          obtain ⟨left,rfl,mid,right⟩ := one
          simp only [Expr.writtenBlocks,blocks_rows,List.append_assoc] at two
          obtain ⟨p,q⟩ := (agree_append left).mp two
          obtain ⟨q,r⟩ := (agree_append mid).mp q
          exact ⟨c,h,some fs,rfl,⟨left,p⟩,⟨mid,q⟩,.some (agree_rows.mp ⟨Option.some.inj right,r⟩)⟩
    | _ => cases same
  · rintro ⟨c,h,fs,rfl,⟨one,p⟩,⟨two,q⟩,rest⟩
    cases rest with
    | none =>
      exact ⟨by simp only [Expr.writtenTargetView,one,two],by
        simp only [Expr.writtenBlocks,List.append_nil]
        exact (agree_append one).mpr ⟨p,q⟩⟩
    | some rest =>
      obtain ⟨three,r⟩ := agree_rows.mpr rest
      exact ⟨by simp only [Expr.writtenTargetView,one,two,three],by
        simp only [Expr.writtenBlocks,blocks_rows,List.append_assoc]
        exact (agree_append one).mpr ⟨p,(agree_append two).mpr ⟨q,r⟩⟩⟩

/-! The same rules for two expressions of one constructor. -/

theorem same_block {a b : Algorithm} : Agree (.algorithmExpr a) (.algorithmExpr b) ↔ Alike a b := by
  constructor
  · intro h
    obtain ⟨_,eq,same⟩ := agree_block.mp h
    cases eq
    exact same
  · exact fun h => agree_block.mpr ⟨_,rfl,h⟩

theorem same_unary {o p : UnaryOp} {a b : Expr} :
    Agree (.unary o a) (.unary p b) ↔ o = p ∧ Agree a b := by
  constructor
  · intro h
    obtain ⟨_,eq,same⟩ := agree_unary.mp h
    cases eq
    exact ⟨rfl,same⟩
  · rintro ⟨rfl,h⟩
    exact agree_unary.mpr ⟨_,rfl,h⟩

theorem same_spread {a b : Expr} : Agree (.sequenceSpread a) (.sequenceSpread b) ↔ Agree a b := by
  constructor
  · intro h
    obtain ⟨_,eq,same⟩ := agree_spread.mp h
    cases eq
    exact same
  · exact fun h => agree_spread.mpr ⟨_,rfl,h⟩

theorem same_binary {o p : BinaryOp} {a b c d : Expr} :
    Agree (.binary o a b) (.binary p c d) ↔ o = p ∧ Agree a c ∧ Agree b d := by
  constructor
  · intro h
    obtain ⟨_,_,eq,same⟩ := agree_binary.mp h
    cases eq
    exact ⟨rfl,same⟩
  · rintro ⟨rfl,h⟩
    exact agree_binary.mpr ⟨_,_,rfl,h⟩

theorem same_comparison {a c : Expr} {ls ms : List ComparisonLink} :
    Agree (.comparison a ls) (.comparison c ms) ↔ Agree a c ∧ List.Forall₂ Linking ls ms := by
  constructor
  · intro h
    obtain ⟨_,_,eq,same⟩ := agree_comparison.mp h
    cases eq
    exact same
  · exact fun h => agree_comparison.mpr ⟨_,_,rfl,h⟩

theorem same_index {a c : Expr} {es fs : List Expr} :
    Agree (.index a es) (.index c fs) ↔ Agree a c ∧ List.Forall₂ Agree es fs := by
  constructor
  · intro h
    obtain ⟨_,_,eq,same⟩ := agree_index.mp h
    cases eq
    exact same
  · exact fun h => agree_index.mpr ⟨_,_,rfl,h⟩

theorem same_call {a c : Expr} {es fs : List Expr} :
    Agree (.call a es) (.call c fs) ↔ Agree a c ∧ List.Forall₂ Agree es fs := by
  constructor
  · intro h
    obtain ⟨_,_,eq,same⟩ := agree_call.mp h
    cases eq
    exact same
  · exact fun h => agree_call.mpr ⟨_,_,rfl,h⟩

theorem same_list {es fs : List Expr} :
    Agree (.listLiteral es) (.listLiteral fs) ↔ List.Forall₂ Agree es fs := by
  constructor
  · intro h
    obtain ⟨_,eq,same⟩ := agree_list.mp h
    cases eq
    exact same
  · exact fun h => agree_list.mpr ⟨_,rfl,h⟩

theorem same_capture {es fs : List Expr} :
    Agree (.capture es) (.capture fs) ↔ List.Forall₂ Agree es fs := by
  constructor
  · intro h
    obtain ⟨_,eq,same⟩ := agree_capture.mp h
    cases eq
    exact same
  · exact fun h => agree_capture.mpr ⟨_,rfl,h⟩

theorem same_dot {a b f h : Expr} {n m : Ident} {us vs : Option (List Expr)} :
    Agree (.dotMember a n f us) (.dotMember b m h vs) ↔
      n = m ∧ Agree a b ∧ Agree f h ∧ Option.Rel (List.Forall₂ Agree) us vs := by
  constructor
  · intro h
    obtain ⟨_,_,_,eq,same⟩ := agree_dot.mp h
    cases eq
    exact ⟨rfl,same⟩
  · rintro ⟨rfl,h⟩
    exact agree_dot.mpr ⟨_,_,_,rfl,h⟩

end RustM4.CoreTree
