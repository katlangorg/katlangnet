import Proofs.M4.RootlessRun

/-! A concrete input at both sides of the public execution cutoff.
Keep the padding in the submitted text. The horizontal suffix adds
no terminal and moves none of the identifier spans. -/

namespace RustM4.IdentityInput

open Aeneas.Std katlang_kernel RustM2

def source := Encoding.units "Id(a) = a\nId(true)"

theorem size : source.length = 18 := by decide

def text (n : Nat) (bound : n ≤ 4097) : Text :=
  Slice.from (source ++ List.replicate (n - source.length) 32#u16) (by
    rw [List.length_append,List.length_replicate,size]
    have := RustM3.Driver.platform
    omega)

theorem padded {n : Nat} (lo : 18 ≤ n) (hi : n ≤ 4097) :
    (text n hi).val.length = n ∧
    (text n hi).val = source ++ List.replicate (n - source.length) 32#u16 := by
  refine ⟨?_,by rw [text,Slice.from_val]⟩
  rw [text,Slice.from_val,List.length_append,List.length_replicate,size]
  omega

abbrev ps : Vec syntax.Parameter :=
  alloc.vec.Vec.from [⟨⟨3#usize,4#usize⟩,false⟩] (by
    simp only [List.length_cons,List.length_nil]
    have := RustM3.Driver.platform
    omega)

abbrev args : Vec syntax.Argument :=
  alloc.vec.Vec.from [⟨⟨.Literal (.Boolean true),⟨13#usize,17#usize⟩⟩,false⟩] (by
    simp only [List.length_cons,List.length_nil]
    have := RustM3.Driver.platform
    omega)

def app : syntax.Application :=
  let mark : Span := ⟨8#usize,9#usize⟩
  ⟨⟨0#usize,2#usize⟩,ps,⟨.Reference mark,mark⟩,⟨10#usize,12#usize⟩,
    ⟨10#usize,18#usize⟩,args⟩

def parsed : Parsed := ⟨.Application app,none⟩

private def tokens : List Tok :=
  [⟨.Name,⟨0#usize,2#usize⟩⟩,⟨.Open,⟨2#usize,3#usize⟩⟩,⟨.Name,⟨3#usize,4#usize⟩⟩,
   ⟨.Close,⟨4#usize,5#usize⟩⟩,⟨.Equal,⟨6#usize,7#usize⟩⟩,⟨.Name,⟨8#usize,9#usize⟩⟩,
   ⟨.Line,⟨9#usize,10#usize⟩⟩,⟨.Name,⟨10#usize,12#usize⟩⟩,⟨.Open,⟨12#usize,13#usize⟩⟩,
   ⟨.Boolean true,⟨13#usize,17#usize⟩⟩,⟨.Close,⟨17#usize,18#usize⟩⟩]

private theorem rows : RustM2.Rows tokens parsed := by
  exact RustM2.Rows.call (before := []) (between := []) (after := [])
    (n := ⟨0#usize,2#usize⟩) (l := ⟨2#usize,3#usize⟩) (r := ⟨4#usize,5#usize⟩)
    (eq := ⟨6#usize,7#usize⟩) (lf := ⟨9#usize,10#usize⟩) (c := ⟨10#usize,12#usize⟩)
    (o := ⟨12#usize,13#usize⟩) (z := ⟨17#usize,18#usize⟩)
    ps app.body args (.some (.one (.fixed (s := ⟨3#usize,4#usize⟩))))
    (.parameter (s := ⟨8#usize,9#usize⟩))
    (.some (.one (.one (.boolean (b := true) (s := ⟨13#usize,17#usize⟩)))))

private theorem spaces (k i : Nat) : Spells i (List.replicate k 32#u16) [] := by
  induction k generalizing i with
  | zero => exact .nil _
  | succ k ih =>
    rw [List.replicate_succ]
    exact .space (by unfold horizontal; decide) (ih _)

private theorem spell (k : Nat) : Spells 0 (source ++ List.replicate k 32#u16) tokens := by
  refine Spells.word (rest := [100#u16]) (by unfold letter; decide)
    (by unfold constituent letter; decide) ?_ (.id (by decide)) rfl rfl ?_
  · intro v h; cases Option.some.inj h; unfold constituent letter; decide
  refine .symbol .left rfl rfl ?_
  refine Spells.word (rest := []) (by unfold letter; decide)
    (by simp) ?_ (.id (by decide)) rfl rfl ?_
  · intro v h; cases Option.some.inj h; unfold constituent letter; decide
  refine .symbol .right rfl rfl (.space (by unfold horizontal; decide) ?_)
  refine .symbol .equal rfl rfl (.space (by unfold horizontal; decide) ?_)
  refine Spells.word (rest := []) (by unfold letter; decide)
    (by simp) ?_ (.id (by decide)) rfl rfl ?_
  · intro v h; cases Option.some.inj h; unfold constituent letter; decide
  refine .symbol .lf rfl rfl ?_
  refine Spells.word (rest := [100#u16]) (by unfold letter; decide)
    (by unfold constituent letter; decide) ?_ (.id (by decide)) rfl rfl ?_
  · intro v h; cases Option.some.inj h; unfold constituent letter; decide
  refine .symbol .left rfl rfl ?_
  refine Spells.word (rest := [114#u16,117#u16,101#u16]) (by unfold letter; decide)
    (by unfold constituent letter; decide) ?_ (.yes rfl) rfl rfl ?_
  · intro v h; cases Option.some.inj h; unfold constituent letter; decide
  exact .symbol .right rfl rfl (spaces _ _)

theorem clean : issueFor parsed = none := by rfl

theorem input {n : Nat} (lo : 18 ≤ n) (hi : n ≤ 4097) (short : n ≤ 4096) :
    Input (text n hi) parsed := by
  refine ⟨(padded lo hi).1.trans_le short,⟨tokens,by rw [(padded lo hi).2]; exact spell _,rows⟩,?_⟩
  change Closed _ app none
  constructor
  · unfold ident unitsAt
    rw [(padded lo hi).2]
    change "Id" ∉ ["MinDecimalPlaces","MaxDecimalPlaces"]
    decide
  · unfold ident unitsAt
    rw [(padded lo hi).2]
    rfl
  · simp [app,args]
  · simp [app,ps,names]
  · simp [app,ps,names]
    unfold ident unitsAt
    rw [(padded lo hi).2]
    rfl
  · exact .inr rfl

end RustM4.IdentityInput
