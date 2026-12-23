import Proofs.Driver.CountView

/-! Classify an item as uncertain, finished or requiring its own bundle traversal. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {t : raw.Tree} {v : Reader}

variable {x : Pat}

variable {rows : counts.Rows} {n' : Nat} {list : Bool} {es : List Term} {e : Term}
  {n : raw.Node}

variable {child : Term} {op : Kind} {site : Syntax.Site} {id : raw.Body}

inductive Assesses (t : raw.Tree) (e : Term) : Result counts.Item → Prop where
  | unknown : certain e = none → Assesses t e (.ok .Unknown)
  | done {x : Known} {v : counts.View} : certain e = some x → Account v x (amount e) → Assesses t e (.ok (.Done v))
  | inside {id : raw.Bundle} {list : Bool} {es : List Term} : certain e = (positions es).map (encloseKnown list) →
      Reads t (.bundle id) (.rows es) → amounts es < amount e →
      Assesses t e (.ok (.Rows (freshRows id list)))

theorem Assesses.scalar (h : certain e = some .scalar) :
    Assesses t e (.ok (.Done ⟨1#usize,0#usize⟩)) :=
  .done h ⟨.scalar,positive e,positive e⟩

theorem Assesses.empty (h : certain e = some (.seq [])) :
    Assesses t e (.ok (.Done ⟨0#usize,0#usize⟩)) :=
  .done h ⟨.sequence (by simp) rfl,Nat.zero_le _,positive e⟩

set_option maxHeartbeats 1500000 in
theorem unaryCount {n' : raw.Node} {loc src d}
    (get : t.nodes.val[n.val]? = some ⟨.Unary op n',loc,src,d⟩)
    (h : Reads t (.node n') (.term child)) (site : Syntax.Site) :
    Assesses t (.mk (.unary op child) site) (counts.Tree.count_item t n) := by
  rw [counts.Tree.count_item,Arena.expr get,bind_ok]
  by_cases k : op = .Minus
  · subst op
    cases h with
    | @node _ x _ get read =>
      cases x
      simp only [Arena.expr get,bind_ok]
      cases read <;> simp only [bind_ok,Bool.false_eq_true,↓reduceIte]
      all_goals first | apply Assesses.scalar | apply Assesses.unknown
      all_goals rw [certain.eq_def]
  have no : certain (.mk (.unary op child) site) = none := by
    rw [certain.eq_def]
    split <;> first | rfl | (rename_i eq; cases eq)
    all_goals contradiction
  cases op <;> first | contradiction | (simp only [bind_ok,Bool.false_eq_true,↓reduceIte];exact .unknown no)

end

/-! Blocks contribute only when they have written rows and no opens or declarations. -/

section

variable {t : raw.Tree} {v : Reader}

variable {i : Nat}

variable {rows : counts.Rows} {list : Bool} {es os : List Term} {e : Term} {b : raw.Bundle}
  {n : raw.Node}

variable {site : Syntax.Site} {body : Syntax.Scope} {id : raw.Body}

theorem writtenCount (read : Reads t (.bundle b) (.rows es)) :
    ∃ k, raw.Tree.size t b = .ok k ∧ k.val = es.length := by
  cases read with
  | @bundle b v es get rows =>
    exact ⟨_,sizeOfBundle get,(Arena.index v).trans (items_equal rows)⟩

theorem hasMembers {b : raw.Body} {s : raw.Scope} {ds}
    (get : t.bodies.val[b.val]? = some s)
    (opens : Reads t (.bundle s.opens) (.rows os))
    (decls : Reads t (.declarations s.declarations.val) (.declarations ds)) :
    raw.Tree.declares t b = .ok (!(ds.isEmpty && os.isEmpty)) := by
  have d := declsCount decls
  obtain ⟨i,read,len⟩ := writtenCount opens
  have empty : alloc.vec.Vec.is_empty s.declarations = .ok ds.isEmpty := by
    by_cases nil : ds = []
    · have eq := List.length_eq_zero_iff.mp (by simpa [nil] using d : s.declarations.val.length = 0)
      simp [nil,alloc.vec.Vec.is_empty,eq]
    have ne : s.declarations.val ≠ [] := by simpa [←List.length_eq_zero_iff,d] using nil
    simp [alloc.vec.Vec.is_empty,ne,nil]
  cases ds <;> cases os <;>
    simp [raw.Tree.declares,Arena.scope get,empty,read,eqval,bne_iff_ne,len]

theorem blockCount {loc src d}
    (get : t.nodes.val[n.val]? = some ⟨.Block id,loc,src,d⟩)
    (h : Reads t (.body id) (.scope body)) (site : Syntax.Site) :
    Assesses t (.mk (.block body) site) (counts.Tree.count_item t n) := by
  cases h with
  | @body _ s os ds es index opens decls terms' =>
    obtain ⟨k,read,len⟩ := writtenCount terms'
    rw [counts.Tree.count_item,Arena.expr get,bind_ok]
    simp only [Arena.scope index,hasMembers index opens decls,bind_ok]
    rcases os with _|⟨_,_⟩
    · rcases ds with _|⟨_,_⟩
      · rcases es with _|⟨e,es⟩
        · simp only [read,bind_ok,show k = 0#usize from UScalar.eq_of_val_eq len,↓reduceIte]
          apply Assesses.unknown;rw [certain.eq_def]
        have nz : k ≠ 0#usize := by simp [len]
        simp [read,nz,counts.Rows.new]
        refine .inside (list := false) ?_ terms' ?_
        · simp [certain];rfl
        simp [amounts,termAmount,beneath,bulk_cons,bulk_nil,branch,join_mass,
          contents,terms,declarations]
        omega
      apply Assesses.unknown;rw [certain.eq_def]
    simp
    apply Assesses.unknown;rw [certain.eq_def]

end

/-! Connect the written-count transfer to every raw expression constructor. -/

section

variable {t u : raw.Tree}

variable {x : Pat}

variable {rows : counts.Rows} {ys : List Known} {list spread : Bool} {es os : List Term}
  {e : Term} {b : raw.Bundle} {n : raw.Node}

variable {child : Term} {f : raw.Form} {g : Syntax.Form} {site : Syntax.Site}
  {body : Syntax.Scope}

theorem atCount (h : Reads t (.node n) (.term e)) :
    Assesses t e (counts.Tree.count_item t n) := by
  cases h with
  | @node _ x g get read =>
    cases x with
    | mk f loc src d =>
      cases read with
      | num | boolean | string | placeholder =>
        rw [counts.Tree.count_item,Arena.expr get,bind_ok]
        apply Assesses.scalar;rw [certain.eq_def]
      | empty =>
        rw [counts.Tree.count_item,Arena.expr get,bind_ok]
        apply Assesses.empty;rw [certain.eq_def]
      | load | resolve | grace _ | spread _ | binary _ _ | project _ _ | dot _ _ _
      | comparison _ _ | call _ _ =>
        rw [counts.Tree.count_item,Arena.expr get,bind_ok]
        apply Assesses.unknown;rw [certain.eq_def]
      | block body => exact blockCount get body _
      | unary sub => exact unaryCount get sub _
      | list sub | capture sub =>
        rw [counts.Tree.count_item,Arena.expr get,bind_ok]
        simp only [counts.Rows.new,bind_ok]
        first
        | refine .inside (list := true) ?_ sub ?_
        | refine .inside (list := false) ?_ sub ?_
        · simp [certain];rfl
        simp [amounts,termAmount,beneath]

def spreadRow (e : Term) := match e with
  | .mk (.spread child _) _ => (child,true)
  | e => (e,false)

def expansion (e : Term) : Option (List Known) :=
  (certain (spreadRow e).1).map (gives (spreadRow e).2)

theorem positionHead (e : Term) (es : List Term) :
    positions (e::es) = (do
      let ys ← expansion e
      pure (ys ++ (← positions es))) := by
  cases e with
  | mk f site =>
    cases f <;> simp [positions,expansion,spreadRow,gives,Option.bind_map]

theorem openingAmount (e : Term) : amount (spreadRow e).1 ≤ amount e := by
  cases e with
  | mk f site =>
    cases f <;> try exact Nat.le_refl _
    rw [termAmount]
    simp [spreadRow,beneath,bulk_cons,bulk_nil,amount]

theorem staticSnapshot {q d} (h : Reads t q d) :
    Saved (fun _ => False) t q d := by
  intro u hold
  exact h.extend
    ⟨hold.nodes,fullVector (fun _ _ g => hold.bundles g (fun b => b)),
      fullVector (fun _ _ g => hold.links g (fun b => b)),
      fullVector (fun _ _ g => hold.bodies g (fun b => b)),
      fullVector (fun _ _ g => hold.patterns g (fun b => b)),
      fullVector (fun _ _ g => hold.groups g (fun b => b))⟩

abbrev Watching (t : raw.Tree) (rows : counts.Rows) (es : List Term) :=
  Scanning (fun _ => False) t rows.bundle rows.index es

theorem watchRows (h : Reads t (.bundle b) (.rows es)) (list : Bool) :
    Watching t (freshRows b list) es := by
  cases h with
  | bundle hit read =>
    exact WrittenItems.scan (os := []) ⟨_,hit,staticSnapshot read⟩ rfl

end

end RustM3.Driver
