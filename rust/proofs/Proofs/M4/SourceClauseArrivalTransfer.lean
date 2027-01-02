import Proofs.M4.SourceClauseArrivalContinuations

/-! An open list in progress owns its scratch buffer. At a terminal
step, each iteration can transfer at most one remaining row to the
destination. The checks that follow leave every width unchanged. -/

namespace RustM4.Configured.SourceClauseArrival.Buffers

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open SourceAdmission.SourceBranches.Expansion.ParserJobs
open SourceOwnedList (fields stored buffers Owned Spare Fresh Rests State Outputs Based encloses
  Ready plain done refused then_known then_skip then_scope then_drop)
open ParserRoom.Meter (width reserve)

open ParserRoom declarations

abbrev Into (a : raw.Tree) (s : parser.Stack) (src dest : raw.Bundle) (i : Usize)
    (m : Result ParserRoom.Safe.Components) :=
  Returns (fun out => ∀ xs, (ids a [] xs).Nodup → dest.val ≠ src.val →
    let b := (ParserRoom.Safe.assembled out).tree
    (ParserRoom.Safe.assembled out).stack = s ∧
    bill b [] xs ≤ bill a [] xs + (width a src.val - i.val)) m

def Copies (f : Usize → reader.Reader → raw.Tree → alloc.vec.Vec decimal.Magnitude →
    Declarations → parser.Stack → Option raw.Node → raw.Bundle → raw.Bundle → Result ParserRoom.Safe.Components) :=
  ∀ b dest i r t v c s o, Into t s b dest i (f i r t v c s o b dest)

theorem copied_targets :
    Copies opens.Parser.more_targets_loop0 ∧
    Copies opens.Parser.more_targets_loop2 ∧
    Copies opens.Parser.more_targets_loop4 ∧
    Copies opens.Parser.more_targets_loop6 ∧
    Copies opens.Parser.more_targets_loop9 ∧
    Copies opens.Parser.more_targets_loop11 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro b dest
    first
    | apply opens.Parser.more_targets_loop0.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest i (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop2.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest i (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop4.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest i (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop6.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest i (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop9.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest i (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop11.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Into t s b dest i (loop i r t v c s o))
    · frame_admissible
    intro loop ih i r t v c s o out run xs unique diff
    dsimp only at run
    obtain ⟨item,read,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact ⟨rfl,Nat.le_add_right _ _⟩
    obtain ⟨⟨_,u⟩,normalize,run⟩ := returned run
    obtain ⟨a,push,run⟩ := returned run
    obtain ⟨j,inc,run⟩ := returned run
    have mid : Extent.Path.Fixed t s u.tree u.stack :=
      Extent.Path.normalize_open _ _ _ normalize
    obtain ⟨low,one⟩ := Extent.advance read inc
    have old : width a b.val = width t b.val := by
      simp only [width,(Blocks.put push).other _ diff,mid.bundles]
    have same : ids a [] xs = ids t [] xs := by
      simp only [ids,stored,(Blocks.put push).unaltered,mid.scopes]
    have add : bill a [] xs ≤ bill t [] xs + 1 := by
      have costs : width u.tree = width t := by funext l; simp only [width,mid.bundles]
      have := Meter.limited (Blocks.put push) unique
      unfold bill
      rw [same]
      simpa only [reserve,costs] using this
    obtain ⟨stack,next⟩ := ih j u.input a u.numbers u.declarations u.stack u.result out run
      xs (same ▸ unique) diff
    exact ⟨stack.trans mid.stack,by omega⟩

variable {u : Nat} {xs ys : List Action} {p q : Parser}

set_option maxHeartbeats 1280000 in
theorem more_targets {text} {l : opens.OpenList}
    (h : Held u p.tree p.stack [l.items] xs)
    (after : Machine.Pending q.stack ys)
    (run : opens.Parser.more_targets p text l = .ok q) :
    bill q.tree [] ys ≤ u + 1 := by
  obtain ⟨c0,c2,c4,c6,c9,c11⟩ := copied_targets
  obtain ⟨v1,v3,v5,v7,v10,v12⟩ := Extent.Path.checked_targets
  rw [opens.Parser.more_targets.eq_def] at run
  obtain ⟨n,_,run⟩ := returned run
  obtain ⟨t,write,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  case' true =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨more,_,run⟩ := returned run
    cases more
    case true =>
      rw [Parser.body] at run
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      cases Uses.one_stack after (Targets.pushed h.frames push)
      exact (held_first _).symm ▸ (h.write write).limit
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have copy := c0
    have check := v1
  case' false =>
    obtain ⟨same,_,run⟩ := returned run
    cases same
    case' false =>
      have copy := c11
      have check := v12
    case' true =>
      obtain ⟨eof,_,run⟩ := returned run
      cases eof
      case' true =>
        have copy := c2
        have check := v3
      case' false =>
        obtain ⟨close,_,run⟩ := returned run
        cases close
        case' true =>
          have copy := c4
          have check := v5
        case' false =>
          obtain ⟨semi,_,run⟩ := returned run
          cases semi
          case' true =>
            obtain ⟨_,_,run⟩ := returned run
            obtain ⟨⟨_,_⟩,_,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            have copy := c6
            have check := v7
          case' false =>
            obtain ⟨⟨_,_⟩,_,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            have copy := c9
            have check := v10
  all_goals
    obtain ⟨scope,read,run⟩ := returned run
    obtain ⟨start,_,run⟩ := returned run
    obtain ⟨⟨_,tree,_,_,s,_⟩,transfer,run⟩ := returned run
    obtain ⟨⟨_,a,_,_,v,_⟩,inspect,run⟩ := returned run
    have last : Extent.Path.Fixed tree s a v := check text scope.opens start _ _ inspect
    have finish : q.tree = a ∧ q.stack = v := by
      obtain ⟨group,_,run⟩ := returned run
      cases group
      · cases Result.ok_injective run; exact ⟨rfl,rfl⟩
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨rfl,rfl⟩
    have mid := h.write write
    have apart : scope.opens.val ≠ l.items.val := by
      intro eq
      apply (List.nodup_cons.mp mid.owned.once).1
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨scope,List.mem_of_getElem? (Blocks.read_body read),
        by simp [fields,UScalar.eq_of_val_eq eq]⟩
    obtain ⟨stack,budget⟩ := copy l.items scope.opens 0#usize _ _ _ _ _ _ _ transfer
      xs (unique mid.spend.1.owned) apart
    change s = p.stack at stack
    change bill tree [] xs ≤ bill t [] xs + (width t l.items.val - 0) at budget
    rw [finish.2,last.stack,stack] at after
    cases Uses.one_stack after h.frames
    have same : width a = width tree := by funext j; simp only [width,last.bundles]
    rw [finish.1]
    have eq : bill a [] xs = bill tree [] xs := by
      simp only [bill,ids,reserve,stored,same,last.scopes]
    rw [eq]
    have bound := mid.limit
    rw [drop] at bound
    omega

end RustM4.Configured.SourceClauseArrival.Buffers
