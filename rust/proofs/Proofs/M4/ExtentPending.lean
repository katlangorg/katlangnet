import Proofs.M4.ExtentReserve

/-! Starting, continuing and releasing a pending open list
preserves the scratch reservation as the two callbacks alternate. -/

namespace RustM4.ParserRoom.Extent

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Configured.Absent (Indexed Indices)
open Meter (width reserve Protected keys key)

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action} {p q : Parser}
  {i j k l : Nat} {n : raw.Node} {out : raw.Bundle} {s u : parser.Stack}
  {ks ls : List Nat}

namespace Pass

open Blocks (Typed)
open declarations

variable {list : opens.OpenList}

def Waiting (a : raw.Tree) (s : parser.Stack) (list : opens.OpenList) :=
  ∃ xs, Machine.Pending s xs ∧ Typed xs false ∧
    Stored a (.Body (.More list) :: xs) 0

theorem Waiting.next (h : Waiting p.tree p.stack list)
    (call : Parser.body p (.Target list) = .ok q) : Idle q.tree q.stack := by
  obtain ⟨xs,previous,t,slots,k,v,room⟩ := h
  rw [Parser.body] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨_,Targets.pushed previous push,t.prepend rfl rfl,
    List.forall_mem_cons.mpr ⟨trivial,(List.forall_mem_cons.mp slots).2⟩,k,v,room⟩

theorem Waiting.release (h : Waiting a s list) : Room a s list.items 0#usize ∧
    ∀ l ∈ a.bodies.val, l.opens.val ≠ list.items.val := by
  obtain ⟨xs,previous,t,slots,k,v,room⟩ := h
  exact Extent.release previous t (List.forall_mem_cons.mp slots).2 (k := k) v
    (by simpa [pending] using room)

theorem Waiting.write (h : Start p (.Body (.More list)))
    (call : raw.Tree.put p.tree list.items n = .ok a) : Waiting a p.stack list := by
  obtain ⟨xs,previous,t,saved⟩ := h
  exact ⟨xs,previous,t,saved.change (put call _)⟩

theorem target (h : Start p (.Body (.Target list)))
    (call : Parser.body p (.More list) = .ok q) : Tail q.tree q.stack true 0 := by
  obtain ⟨xs,previous,t,slots,k,v,room⟩ := h
  rw [Parser.body] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨_,Targets.pushed previous push,t.prepend rfl rfl,
    List.forall_mem_cons.mpr ⟨trivial,(List.forall_mem_cons.mp slots).2⟩,k,v,room⟩

theorem new_list (h : Idle a s)
    (make : raw.Tree.bundle a = .ok (list.items,b)) : Waiting b s list := by
  obtain ⟨xs,previous,t,slots,k,v,room⟩ := h
  have work := scratch (ks := keys xs) make
  obtain ⟨j,w,cap⟩ := work.apply v
  refine ⟨xs,previous,t,List.forall_mem_cons.mpr
    ⟨trivial,fun z mem => work.toGrowth.slot (slots _ mem)⟩,j,w,?_⟩
  simp only [List.map_cons,List.sum_cons,pending]
  omega

theorem allocate {next : raw.Bundle × raw.Tree → Result Parser}
    (tail : ∀ i t, ∃ (l : opens.OpenList) (r : Parser), l.items = i ∧ r.tree = t ∧
      r.stack = s ∧ next (i,t) = Parser.body r (.Target l)) :
    Stays a s (Aeneas.Std.bind (raw.Tree.bundle a) next) := by
  intro q get h
  obtain ⟨⟨i,t⟩,make,get⟩ := returned get
  obtain ⟨l,r,eq,tree,stack,callback⟩ := tail i t
  rw [callback] at get
  apply Waiting.next _ get
  rw [tree,stack]
  apply new_list h
  rwa [eq]

theorem begin_open (p : Parser) (scope : ScopeState) :
    Stays p.tree p.stack (opens.Parser.begin_open p scope) := by
  unfold opens.Parser.begin_open
  repeat' first
    | (apply allocate;intro i t;refine ⟨_,_,?_,?_,?_,rfl⟩ <;> rfl)
    | extent_step

end Pass

end RustM4.ParserRoom.Extent
