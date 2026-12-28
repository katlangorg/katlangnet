import Proofs.M4.Prefix

/-! The two occurrences of true share a node. Moving x changes the
prefix, and editing just the second occurrence is observable too. -/

namespace RustM4.Rows.Example

open Aeneas.Std katlang_kernel HostTree

def single {α : Type} (x : α) : alloc.vec.Vec α :=
  .from [x] (by have := RustM2.room; simp; omega)

def parameter : graph.Pattern :=
  ⟨.Bind ⟨.New,none,0#usize,.Normal,none,false,0#usize⟩,none,none⟩

def row : alloc.vec.Vec graph.Node :=
  .from [0#usize,0#usize,1#usize,2#usize] (by have := RustM2.room; simp; omega)

def body : graph.Algorithm :=
  ⟨1#usize,1#usize,none,false,none,.Inferred,false,0#usize,0#usize,.new _,1#usize,.new _,none⟩

def arena : graph.Graph :=
  { levels := .new _, next_identity := 2#usize
    names := ⟨⟨.new _,.new _⟩,single (.Text (single 120#u16))⟩
    nodes := .from [⟨.Boolean true,none,none⟩,⟨.Parameter 0#usize,none,none⟩,
      ⟨.Boolean false,none,none⟩] (by have := RustM2.room; simp; omega)
    rows := .from [.new _,row] (by have := RustM2.room; simp; omega)
    links := .new _, patterns := single (single parameter), bodies := single body, members := .new _ }

def wired (xs : List KatLang.Expr) : KatLang.Algorithm :=
  .mk none [.capture ⟨"x",.normal⟩] [] [] xs (stamp body)

def actual := wired [.boolLiteral true,.boolLiteral true,.param "x",.boolLiteral false]

def moved := wired [.param "x",.boolLiteral true,.boolLiteral true,.boolLiteral false]

def edited := wired [.boolLiteral true,.boolLiteral false,.param "x",.boolLiteral false]

theorem original (e : exposure.Exposure) : Decodes e arena 0#usize (fun _ => "x") actual := by
  have word : Worded arena (fun _ => "x") 0#usize := by
    change some (Words.Word.text [120#u16]) = some (.text (RustM2.Encoding.units "x"))
    rfl
  have yes : View arena (reads e) (fun _ => "x") (.node 0#usize) (.expr (.boolLiteral true)) :=
    .node (v := ⟨.Boolean true,none,none⟩) rfl .bool
  have input : View arena (reads e) (fun _ => "x") (.node 1#usize) (.expr (.param "x")) :=
    .node (v := ⟨.Parameter 0#usize,none,none⟩) rfl (.parameter word)
  have no : View arena (reads e) (fun _ => "x") (.node 2#usize) (.expr (.boolLiteral false)) :=
    .node (v := ⟨.Boolean false,none,none⟩) rfl .bool
  exact .ordinary (a := body) (w := false) (v := single parameter) ⟨rfl,rfl,rfl⟩ rfl rfl
    (.capture (b := ⟨.New,none,0#usize,.Normal,none,false,0#usize⟩) rfl rfl word .nil)
    (.bundle (v := .new _) rfl .nil) .members_nil
    (.bundle (v := row) rfl (.cons yes (.cons yes (.cons input (.cons no .nil))))) .root

theorem wrong_rows (e : exposure.Exposure) (word : graph.Name → KatLang.Ident) :
    actual.output.length = moved.output.length ∧ actual.output.length = edited.output.length ∧
    ¬ Decodes e arena 0#usize word moved ∧ ¬ Decodes e arena 0#usize word edited :=
  ⟨rfl,rfl,(original e).changed 0 (by intro eq; cases eq),
    (original e).changed 1 (by intro eq; cases eq)⟩

theorem moved_gate :
    KatLang.rootRowGate? actual [[],[],["x"],[]] =
      some ([.boolLiteral true,.boolLiteral true],["x"]) ∧
    KatLang.rootRowGate? moved [["x"],[],[],[]] = some ([],["x"]) := ⟨rfl,rfl⟩

end RustM4.Rows.Example
