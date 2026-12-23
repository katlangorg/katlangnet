import Proofs.Driver.Dispatch

/-! Only a direct load or a resolved identifier spelled load can denote a directive. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile}

variable {x : Pat}

variable {s : Source} {m : Parser}

open Machine (Steps dispatch)

variable {start : Parser}

variable {id : source.Span} {n : raw.Node} {e : Term}

def loadBytes := Array.to_slice (Array.make 4#usize [108#u8,111#u8,97#u8,100#u8])

theorem testsLoad (w : SourceFile) (id : source.Span) :
    reader.spells w.text id loadBytes = .ok (w.s.spells id "load") := by
  by_cases valid : id.start.val ≤ id.end.val ∧ id.end.val ≤ w.text.val.length
  · rw [Recovery.ordinal _ _ _ valid.1 valid.2]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,spellsAt w _ _ valid.1 valid.2]
    rfl
  have bad : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U16)
      w.text ⟨id.start,id.end⟩ = .ok none := by
    change core.slice.index.SliceIndexRangeUsizeSlice.get ⟨id.start,id.end⟩ w.text = .ok none
    unfold core.slice.index.SliceIndexRangeUsizeSlice.get
    split
    · rename_i h;exact (valid h).elim
    rfl
  have no : w.s.spells id "load" = false := by
    rw [Source.spells,w.start.location.units]
    simp only [decide_eq_false_iff_not]
    exact fun h => valid ⟨h.1,h.2.1⟩
  simp [reader.spells,bad,no]

theorem recognizeLoad (h : Reads m.tree (.node n) (.term e)) (w : SourceFile) :
    Parser.load m w.text n = .ok (isLoad w.s e) := by
  cases h with
  | @node _ x _ get read =>
    obtain ⟨form,loc,written,depth⟩ := x
    rw [Parser.load,Arena.expr get,bind_ok]
    dsimp only at read ⊢
    cases read <;> try rfl
    rename_i node _
    cases node with
    | @node _ x _ hit stored =>
      obtain ⟨form,loc,written,depth⟩ := x
      simp only [Arena.expr hit,bind_ok]
      dsimp only at stored
      cases stored <;> try rfl
      simp [lift]
      exact testsLoad w _

end

/-! A module property requires one row and no opens or declarations. -/

section

variable {w : SourceFile} {t : raw.Tree}

variable {s : Source} {b : Syntax.Arm} {m : Parser} {ds : List Syntax.Declaration}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {os es : List Term}

variable {id : raw.Bundle} {e : Term} {n : raw.Node} {inner : raw.Body}

theorem onlyMissing (h : Reads t (.bundle id) (.rows es)) (notOne : es.length ≠ 1) :
    raw.Tree.only t id = .ok none := by
  cases h with
  | @bundle _ val _ get rows =>
    have here : Fragment.Fields t id val.val := ⟨val,get,rfl⟩
    obtain ⟨size,run,len⟩ := here.size
    simp [raw.Tree.only,run,eqval,len,items_equal rows,notOne]

theorem readOne (h : Reads t (.bundle id) (.rows [e])) :
    ∃ n, raw.Tree.only t id = .ok (some n) ∧ Reads t (.node n) (.term e) := by
  cases h with
  | @bundle _ val _ get rows =>
    have pos := items_equal rows
    have single : ∃ n, val.val = [n] := List.length_eq_one_iff.mp pos
    obtain ⟨n,eq⟩ := single
    rw [eq] at rows
    cases rows with
    | rows_cons node _ => exact ⟨n,Fragment.Fields.only ⟨val,get,eq⟩,node⟩

def rowIsLoad (w : SourceFile) (m : Parser) (b : raw.Bundle) : Result Bool := do
  let opt ← raw.Tree.only m.tree b
  match opt with
  | none => .ok false
  | some n => Parser.load m w.text n

theorem singleDirective (h : Reads m.tree (.bundle id) (.rows es)) (w : SourceFile)
    (block : Bool) :
    rowIsLoad w m id = .ok (moduleBody w.s (.mk [] [] es block)) := by
  match es with
  | [] => simp [rowIsLoad,onlyMissing h (by simp),moduleBody]
  | [e] =>
    obtain ⟨n,sole,node⟩ := readOne h
    simp [rowIsLoad,sole,recognizeLoad node,moduleBody]
  | _::_::_ => simp [rowIsLoad,onlyMissing h (by simp),moduleBody]

def moduleTest (w : SourceFile) (m : Parser) (b : raw.Body) : Result Bool := do
  let declared ← raw.Tree.declares m.tree b
  if declared then .ok false
  else do
    let scope ← raw.Tree.scope m.tree b
    rowIsLoad w m scope.output

theorem testModule (h : Reads m.tree (.body inner) (.scope body)) (w : SourceFile) :
    moduleTest w m inner = .ok (moduleBody w.s body) := by
  cases h with
  | @body _ scope os ds rows loc opens decls out =>
    cases opens with
    | @bundle _ val _ pos read =>
      have test := Arena.declaration loc (opens := val.val) ⟨val,pos,rfl⟩
      have opened : val.val.isEmpty = os.isEmpty := by
        have size := items_equal read
        generalize val.val = ns at size ⊢
        cases ns <;> cases os <;> first | rfl | simp at size
      have published : scope.declarations.val.isEmpty = ds.isEmpty := by
        have same := declsEmpty decls
        generalize scope.declarations.val = ns at same ⊢
        cases ns <;> cases ds <;> first | rfl | simp at same
      rw [opened,published] at test
      rw [moduleTest,test,bind_ok]
      cases os <;> cases ds <;> first | rfl |
        (simp [Arena.scope loc];exact singleDirective out w scope.written_block)

end

/-! A non-block right hand side owns a body with its rows and an empty open list. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v : Reader}

variable {b : Syntax.Arm} {m q : Parser} {items : Items}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {es : List Term}

variable {id : raw.Bundle}

structure Placed (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (id : raw.Bundle)
    (es : List Term) (b : raw.Body) (q : Parser) : Prop extends Live w r p q where
  base : Base m q
  run : ∀ stack, Parser.output_body {m with stack := stack} id = .ok (b,{q with stack := stack})
  body : Saved r q.tree (.body b) (.scope (bodyFor es))
  size : scopeAmount (bodyFor es) ≤ amounts es
  cost : bill q p ≤ bill m p + 2

def makeOutput (m : Parser) (id : raw.Bundle) : Result (raw.Body × Parser) := do
  let (b,t) ← raw.Tree.body m.tree id false
  .ok (b,{m with tree := t})

theorem makeBody (h : Live w r p m)
    (ready : Saved r m.tree (.bundle id) (.rows es))
    (room : m.tree.bodies.val.length < Usize.max) (space : m.tree.bundles.val.length < Usize.max)
    (plain : bodyFor es = .mk [] [] es false)
    (run : ∀ stack, Parser.output_body {m with stack := stack} id =
      makeOutput {m with stack := stack} id) :
    ∃ b q, Placed w r m p id es b q := by
  let t := Arena.addBody m.tree id false room space
  have base : Extends m.tree t :=
    ⟨fun _ _ h => h,fun _ _ h => Arena.earlier h _ space,fun _ _ h => h,
      fun _ _ h => Arena.earlier h _ room,fun _ _ h => h,fun _ _ h => h⟩
  have loaded : ∀ k, r k → existsAt t k := by
    intro k hit
    have old := h.ownedSlots k hit
    cases k <;> simp [existsAt,t,Arena.addBody,Arena.list] at old ⊢ <;> omega
  have live := h.transport (supports base _) (Preserves.refl _ _) rfl loaded
  refine ⟨Arena.fresh m.tree.bodies,{m with tree := t},live,⟨base,fun _ _ h => h,fun _ _ h => h⟩,
    ?_,?_,?_,?_⟩
  · intro stack
    simp [run,makeOutput,Arena.body _ _ _ room space,t]
  · rw [plain]
    have free : ¬r (.body (Arena.fresh m.tree.bodies)) :=
      freshOutside h (by simp [existsAt,Arena.index])
    have vacant : ¬r (.items (Arena.fresh m.tree.bundles)) :=
      freshOutside h (by simp [existsAt,Arena.index])
    exact (CompleteScope.closed (v := Arena.vacant id (Arena.fresh m.tree.bundles) false)
      (Arena.newest _ _ room) free (fun _ keep => .bundle (keep.bundles (Arena.newest _ _ space) vacant) .rows_nil)
      (fun _ _ => .decls_nil) (ready.grow base)).saved
  · rw [plain,plainScopeAmount]
  simp [bill,t,Arena.addBody,Arena.list]
  omega

end

end RustM3.Driver
