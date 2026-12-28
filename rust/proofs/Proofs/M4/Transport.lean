import Relations.M4.Demand
import Proofs.M4.Demand
import Proofs.M4.Edits

/-! M4 whole-algorithm transport of a rewritten body. Every successful
run either keeps the graph or replaces one declaration. The target is
the rewritten sole row, not a reconstruction from a name or the raw
occurrence. A reference and a carrier have different member semantics
even when they have the same target. The settled structural queries
decide the link. Their own specification is a separate obligation. -/

namespace RustM4.Transport

open Aeneas.Std katlang_kernel Lowering RustM2

abbrev Facts := «structure».Facts

def sole : List graph.Node → Option graph.Node
  | [n] => some n
  | _ => none

/-- An alias keeps the identity, the opens and the members of its body. -/
def publication (a : graph.Algorithm) (n : graph.Node) (reference live : Bool) :
    graph.Algorithm :=
  {a with kind := .Alias n reference live, output := 0#usize}

structure Replaced (g u : graph.Graph) (i : graph.Instance) (a : graph.Algorithm) : Prop where
  here : u.bodies.val[i.val]? = some a
  others : ∀ j : graph.Instance, j ≠ i → u.bodies.val[j.val]? = g.bodies.val[j.val]?
  count : u.bodies.val.length = g.bodies.val.length
  arena : {u with bodies := g.bodies} = g

structure Transported (g : graph.Graph) (m : overlay.Map) (f : Facts) (s : signature.Selection)
    (i : graph.Instance) (a : graph.Algorithm) (n : graph.Node) (reference live : Bool) :
    Prop where
  row : ∃ v, g.rows.val[a.output.val]? = some v ∧ v.val = [n]
  free : ∃ v, g.patterns.val[a.parameters.val]? = some v ∧ v.val = []
  shape : «structure».unbraced g i = .ok reference
  ordinary : rewrite.directive g f i = .ok false
  answers : ∃ link ep last,
    «structure».queries.Facts.formation f g i = .ok (link,ep) ∧
    (match link with
      | .Target _ => True
      | .Runtime _ => rewrite.supplied g m n = .ok true
      | .Pending | .Calculation => False) ∧
    rewrite.completed g f i ep = .ok last ∧ rewrite.runtime g f s last = .ok live ∧
    (live = true ∨ ∃ j, ep = .Body j ∨ ep = .Runtime j)

variable {g u : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
variable {m : overlay.Map} {f : Facts} {s : signature.Selection}

theorem body (atI : g.bodies.val[i.val]? = some a) : graph.Graph.body g i = .ok a := by
  simp [graph.Graph.body,fetch,atI]

theorem braces {b : Bool} (stored : g.bodies.val[i.val]? = some a)
    (run : «structure».unbraced g i = .ok b) :
    b = true ↔ a.block = false ∧ a.module = none ∧ a.properties.val = [] ∧
      ∃ v, g.rows.val[a.opens.val]? = some v ∧ v.val = [] := by
  rw [«structure».unbraced,body stored,bind_ok] at run
  cases block : a.block with
  | true =>
    simp [block] at run
    simp [run]
  | false =>
    by_cases module : a.module = none
    case neg =>
      simp [block,module] at run
      simp [run,module]
    cases props : a.properties.val with
    | cons =>
      simp [block,module,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,props] at run
      simp [run]
    | nil =>
      cases row : g.rows.val[a.opens.val]? with
      | none =>
        simp [block,module,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,props,
          graph.Graph.bundle_items,fetch,row] at run
      | some v =>
        simp [block,module,alloc.vec.Vec.is_empty,alloc.vec.Vec.length,props,
          graph.Graph.bundle_items,fetch,row,core.slice.Slice.is_empty,Slice.length] at run
        simp [module,← run]

theorem only_read {k : graph.Rows} {o : Option graph.Node}
    (run : graph.Graph.only g k = .ok o) :
    ∃ v, g.rows.val[k.val]? = some v ∧ o = sole v.val := by
  cases read : g.rows.val[k.val]? with
  | none => simp [graph.Graph.only,graph.Graph.bundle_items,fetch,read] at run
  | some v =>
    have access : graph.Graph.bundle_items g k = .ok (alloc.vec.Vec.deref v) := by
      simp [graph.Graph.bundle_items,fetch,read]
    refine ⟨v,rfl,?_⟩
    rw [graph.Graph.only,access,bind_ok] at run
    cases h : v.val with
    | nil =>
      simp [h] at run
      simp [run,sole]
    | cons x xs =>
      cases xs with
      | nil =>
        simp [fetch,h,RustM2.eqval] at run
        simp [← run,sole]
      | cons =>
        simp [h] at run
        simp [run,sole]

theorem only_some {k : graph.Rows} {v n} (read : g.rows.val[k.val]? = some v)
    (one : v.val = [n]) : graph.Graph.only g k = .ok (some n) := by
  have access : graph.Graph.bundle_items g k = .ok (alloc.vec.Vec.deref v) := by
    simp [graph.Graph.bundle_items,fetch,read]
  rw [graph.Graph.only,access,bind_ok]
  simp [fetch,one]

def commit (g : graph.Graph) (i : graph.Instance) (a : graph.Algorithm)
    (n : graph.Node) (reference live : Bool) : graph.Graph :=
  let b := {a with kind := graph.Definition.Alias n reference live}
  put (put g i b) i {b with output := 0#usize}

theorem stored (address : g.bodies.val[i.val]? = some a) (n : graph.Node)
    (reference live : Bool) :
    Replaced g (commit g i a n reference live) i (publication a n reference live) := by
  refine ⟨put_self (put_self address _) _,?_,?_,rfl⟩
  · intro j ne
    exact (put_other _ ne _).trans (put_other _ ne _)
  exact (put_length _ _ _).trans (put_length _ _ _)

theorem sole_read {xs : List graph.Node} {n} (h : some n = sole xs) : xs = [n] := by
  cases xs with
  | nil => cases h
  | cons x xs =>
    cases xs with
    | nil => cases h;rfl
    | cons => cases h

/-- A successful run keeps the graph or transports this one body. -/
theorem publish (address : g.bodies.val[i.val]? = some a)
    (run : rewrite.alias g m f s i = .ok u) :
    u = g ∨ ∃ n reference live, Transported g m f s i a n reference live ∧
      Replaced g u i (publication a n reference live) := by
  rw [rewrite.alias] at run
  obtain ⟨⟨link,ep⟩,formed,run⟩ := returned run
  obtain ⟨b,atB,run⟩ := returned run
  cases Result.ok_injective ((body address).symm.trans atB)
  obtain ⟨o,one,run⟩ := returned run
  obtain ⟨v,row,pick⟩ := only_read one
  cases o with
  | none => exact .inl (Result.ok_injective run).symm
  | some n =>
    obtain ⟨go,opened,run⟩ := returned run
    cases go with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at run
      exact .inl (Result.ok_injective run).symm
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨ps,params,run⟩ := returned run
      obtain ⟨empty,none',run⟩ := returned run
      cases empty with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte] at run
        exact .inl (Result.ok_injective run).symm
      | true =>
        simp only [↓reduceIte] at run
        obtain ⟨last,complete,run⟩ := returned run
        obtain ⟨live,flag,run⟩ := returned run
        have free : ∃ v, g.patterns.val[a.parameters.val]? = some v ∧ v.val = [] := by
          cases read : g.patterns.val[a.parameters.val]? with
          | none => simp [graph.Graph.items,fetch,read] at params
          | some v =>
            simp [graph.Graph.items,fetch,read] at params
            subst ps
            exact ⟨v,rfl,by simpa [core.slice.Slice.is_empty,Slice.length] using none'⟩
        have link' : (match (generalizing := false) link with
            | .Target _ => True
            | .Runtime _ => rewrite.supplied g m n = .ok true
            | .Pending | .Calculation => False) := by
          cases link with
          | Pending | Calculation => cases Result.ok_injective opened
          | Runtime _ => exact opened
          | Target _ => trivial
        have finish (closed : live = true ∨ ∃ j, ep = .Body j ∨ ep = .Runtime j)
            (run : (do
              let b ← rewrite.directive g f i
              if b then .ok g
              else do
                let r ← «structure».unbraced g i
                let (a1,back) ← graph.Graph.edit g i
                let g1 := back {a1 with kind := graph.Definition.Alias n r live}
                let (a2,back1) ← graph.Graph.edit g1 i
                .ok (back1 {a2 with output := 0#usize}) : Result graph.Graph) = .ok u) :
            u = g ∨ ∃ n reference live, Transported g m f s i a n reference live ∧
              Replaced g u i (publication a n reference live) := by
          obtain ⟨skip,direct,run⟩ := returned run
          cases skip with
          | true =>
            simp only [↓reduceIte] at run
            exact .inl (Result.ok_injective run).symm
          | false =>
            simp only [Bool.false_eq_true,↓reduceIte] at run
            obtain ⟨r,plain,run⟩ := returned run
            have done : commit g i a n r live = u := by
              simpa [edit address,edit (put_self address _),commit] using run
            subst u
            exact .inr ⟨n,r,live,⟨⟨v,row,sole_read pick⟩,free,plain,direct,
              link,ep,last,formed,link',complete,flag,closed⟩,stored address n r live⟩
        cases live with
        | true =>
          simp only [↓reduceIte] at run
          exact finish (.inl rfl) run
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte] at run
          cases ep with
          | Pending | Refused =>
            simp at run
            exact .inl run.symm
          | Body j => exact finish (.inr ⟨j,.inl rfl⟩) (by simpa using run)
          | Runtime j => exact finish (.inr ⟨j,.inr rfl⟩) (by simpa using run)

/-- The conditions are also sufficient. No transportable body is left. -/
theorem transports {n reference live} (address : g.bodies.val[i.val]? = some a)
    (h : Transported g m f s i a n reference live) :
    ∃ u, rewrite.alias g m f s i = .ok u ∧
      Replaced g u i (publication a n reference live) := by
  obtain ⟨link,ep,last,formed,link',complete,flag,closed⟩ := h.answers
  obtain ⟨v,row,one⟩ := h.row
  obtain ⟨ps,params,empty⟩ := h.free
  refine ⟨commit g i a n reference live,?_,stored address n reference live⟩
  have items : graph.Graph.items g a.parameters = .ok (alloc.vec.Vec.deref ps) := by
    simp [graph.Graph.items,fetch,params]
  rw [rewrite.alias,formed,bind_ok]
  change Aeneas.Std.bind (graph.Graph.body g i) _ = _
  rw [body address,bind_ok,only_some row one,bind_ok]
  rcases link with _|_|_|_
  case Pending => exact link'.elim
  case Calculation => exact link'.elim
  all_goals
    cases live with
    | true =>
      simp [link',items,empty,complete,flag,h.ordinary,h.shape,edit address,
        edit (put_self address _),commit]
    | false =>
      obtain ⟨j,rfl | rfl⟩ := closed.resolve_left Bool.false_ne_true <;>
        simp [link',items,empty,complete,flag,h.ordinary,h.shape,edit address,
          edit (put_self address _),commit]

/-- Rewrite of the declaration payload does not allocate a new
identity. Identification of modified declarations follows this pass. -/
theorem carries (a : graph.Algorithm) (n : graph.Node) (reference live : Bool) :
    let published := publication a n reference live
    published.identity = a.identity ∧ published.written = a.written ∧
    published.opens = a.opens ∧ published.kind = .Alias n reference live ∧
    published.output = 0#usize := by simp [publication]

end RustM4.Transport
