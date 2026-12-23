import Proofs.Driver.GroupCompletion
import Proofs.Driver.OpenSlots

/-! Finalizing a family changes at most its own classification. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {r : Mask} {t : raw.Tree} {v : Reader}

variable {x : Pat} {i j : Nat}

variable {idx : Usize} {cs : raw.Clauses} {m q : Parser}

variable {first : raw.Clause}

variable {v' : raw.Grouping}

theorem closeHolds (open' : r (.group idx)) (cs : raw.Clauses) (kind : raw.Grouping) :
    Holds t r (closedTree t idx cs kind) := by
  cases kind
  · exact alteredGroup _ _ _ open'
  · exact Holds.now _ _

theorem closeHeight (t : raw.Tree) (idx : raw.Group) (cs : raw.Clauses) (kind : raw.Grouping) :
    (closedTree t idx cs kind).groups.val.length = t.groups.val.length := by
  cases kind <;> simp [closedTree,Fragment.setGroup,write_val]

theorem closeStable (t : raw.Tree) (idx : raw.Group) (cs : raw.Clauses) (kind : raw.Grouping)
    (i : Usize) (ne : i ≠ idx) :
    (closedTree t idx cs kind).groups.val[i.val]? = t.groups.val[i.val]? := by
  cases kind with
  | Conditional => rfl
  | Ordinary => exact Arena.untouched _ _ _ _ (mt UScalar.eq_of_val_eq ne)

theorem closeBase (keep : Base m q) (fresh : m.tree.groups.val.length ≤ idx.val)
    (cs : raw.Clauses) (kind : raw.Grouping) (v : Reader) :
    Base m {q with input := v,tree := closedTree q.tree idx cs kind} := by
  cases kind with
  | Conditional => exact ⟨keep.toExtends,keep.tables,keep.families⟩
  | Ordinary =>
    refine ⟨{keep.toExtends with groups := ?_},keep.tables,keep.families⟩
    intro j x hit
    have := (List.getElem?_eq_some_iff.mp hit).choose
    change (write q.tree.groups idx {cs with grouping := .Ordinary}).val[j]? = some x
    rw [Arena.untouched _ _ _ _ (by omega)]
    exact keep.groups hit

theorem closeOwned {key : Slot} (active : existsAt t key) :
    existsAt (closedTree t idx cs v') key := by
  cases v' <;> cases key <;> first
    | exact active
    | simpa [closedTree,Fragment.setGroup,existsAt,write_val] using active

end

/-! Finalized families are safe for later reads and for the missing-output diagnostic. -/

section

variable {r : Mask} {t u : raw.Tree} {a : Point} {z : Reader}

variable {data : List (List Pat)} {x : Pat} {i : Nat}

variable {s : Source} {arms : List Syntax.Arm} {body : Syntax.Scope} {idx : Usize}
  {b : Syntax.Arm} {n : Nat} {cs : raw.Clauses} {f : Family} {mask : Mask} {tag : Bool}
  {m y : Parser} {g : Group}

variable {k : Usize} {first : raw.Clause} {fact : Facts}

variable {v' : raw.Grouping}

theorem closeCertificate (h : Certified r m.tree m.declarations)
    (open' : r (.group idx)) (free : ¬mask (.group idx))
    (safe : Preserves r m.tree mask)
    (info : Assembled s r m.tree cs f g.arms tag)
    (metaAt : m.declarations.families.val[idx.val]? = some f)
    (stored : (closedTree m.tree idx cs v').groups.val[idx.val]? = some {cs with grouping := v'}) :
    Certified mask (closedTree m.tree idx cs v') m.declarations := by
  intro i x hit code
  have hold := closeHolds (t := m.tree) open' cs v'
  by_cases same : i = idx
  · subst i
    rw [stored] at hit
    cases hit
    obtain ⟨_,k,_,at',row⟩ := info.stored.nth (n := 0) (b := g.first) rfl
    obtain ⟨_,fact⟩ := row.summary
    obtain ⟨first,rest⟩ := g
    obtain ⟨a,body⟩ := first
    exact ⟨free,_,k,a,body,rest,metaAt,at',fact.first,info.stored.read.weaken hold safe⟩
  rw [closeStable _ _ _ _ _ same] at hit
  obtain ⟨inactive,y,z,b,d,arms',loc,get,first,read⟩ := h i x hit code
  exact ⟨fun act => inactive (safe _ (List.getElem?_eq_some_iff.mp hit).choose act),y,z,b,d,arms',
    loc,get,first,read.weaken hold safe⟩

theorem closeDeclaration (open' : r (.group idx)) (free : ¬mask (.group idx))
    (safe : Preserves r t mask)
    (info : Assembled s r t cs f g.arms (Grammar.armHead g.first).isPublic)
    (stored : (closedTree t idx cs g.data.kind).groups.val[idx.val]? =
      some {cs with grouping := g.data.kind}) :
    Saved mask (closedTree t idx cs g.data.kind)
      (.declaration (.Clauses idx)) (.declaration g.declaration) := by
  have eq : Storage.family {cs with grouping := g.data.kind} = g.data := by
    simp [Storage.family,Group.data,info.written,info.marker,tagAt]
  have bs := info.stored.read.weaken (closeHolds open' cs g.data.kind) safe
  intro u hold
  unfold Group.declaration
  rw [←eq]
  exact .group (hold.groups stored free) (bs hold)

end

/-! The caller discharges the whole-family premises and publishes the completed tree. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v : Reader}

variable {data : List (List Pat)}

variable {s : Source} {arms : List Syntax.Arm} {idx : Usize} {cs : raw.Clauses} {f : Family}
  {mask : Mask} {m q : Parser} {g : Group}

variable {k : Usize}

structure Filed (w : SourceFile) (mask : Mask) (m q : Parser)
    (idx : raw.Group) (g : Group) (p : Point) : Prop
    extends Live w mask (logged p (familyChecks g)) q where
  run : ∀ stack, Parser.complete_group {m with stack := stack} idx = .ok {q with stack := stack}
  saved : Saved mask q.tree (.declaration (.Clauses idx)) (.declaration g.declaration)
  held : Holds m.tree (onlySlot (.group idx)) q.tree
  decls : q.declarations = m.declarations
  price : (familyChecks g).length ≤ 6*g.arms.length
  size : ∀ a, bill q a = bill m a

theorem finalize (live : Live w r p m)
    (open' : r (.group idx)) (free : ¬mask (.group idx)) (sub : ∀ k, mask k → r k)
    (info : Joined w.s r m idx g) (room : Space w p (6*g.arms.length)) :
    ∃ q, Filed w mask m q idx g p := by
  obtain ⟨cs,f,loc,at',h⟩ := info
  obtain ⟨v,out⟩ := checkGroup loc at' h live.toAt room
  have reached := Clauses.stored (h.file loc at') (out.run m.stack)
  let t := closedTree m.tree idx cs g.data.kind
  have safe : Preserves r m.tree mask := fun k _ => sub k
  have keep : Holds m.tree r t := closeHolds open' _ _
  have saved := closeDeclaration open' free safe h reached
  have cert := closeCertificate live.cert open' free safe h at' reached
  refine ⟨{m with input := v,tree := t},
    ⟨out.after.transport keep safe,live.numbers,live.holes,live.assignments,
      live.groups.trans (closeHeight _ _ _ _).symm,cert,?_⟩,out.run,saved,
      closeHolds (r := onlySlot (.group idx)) rfl _ _,rfl,out.cost,?_⟩
  · intro key used
    exact closeOwned (live.ownedSlots key (sub key used))
  intro a
  change bill {m with input := v,tree := closedTree m.tree idx cs g.data.kind} a = _
  cases g.data.kind <;> simp [bill,closedTree,Fragment.setGroup,write_val]

end

end RustM3.Driver
