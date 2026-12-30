import Proofs.M4.MeterCopy
import Proofs.M4.MeterCheck
import Proofs.M4.MeterTargets

/-! Appended items increase a single reserve by one normalization.
At the last item, transfer that reserve to the actual copy loop,
retaining every outer reserve through the checks that follow. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations

private theorem terminal {l : opens.OpenList}
    (used : load b (keys xs) ≤ load a (keys xs) + 256 * (width a l.items.val - (0#usize).val)) :
    total b xs ≤ total a (.Body (.More l) :: xs) - 256 := by
  rw [billing _ _ _ l.items.val rfl]
  simp only [total,dueFee,fee]
  change load b (keys xs) ≤ load a (keys xs) + 256 * (width a l.items.val - 0) at used
  omega

set_option maxHeartbeats 1280000 in
theorem more_targets {text} {xs : opens.OpenList} (h : Start w p q)
    (run : opens.Parser.more_targets p text xs = .ok q) :
    Issued p (.Body (.More xs)) q := by
  obtain ⟨c0,c2,c4,c6,c9,c11⟩ := copied_targets
  obtain ⟨v1,v3,v5,v7,v10,v12⟩ := checked_targets
  rw [opens.Parser.more_targets.eq_def] at run
  obtain ⟨n,_,run⟩ := returned run
  obtain ⟨t,write,run⟩ := returned run
  obtain ⟨token,current,run⟩ := returned run
  obtain ⟨comma,yes,run⟩ := returned run
  cases comma
  case' true =>
    obtain ⟨⟨_,v⟩,take,run⟩ := returned run
    obtain ⟨more,_,run⟩ := returned run
    cases more
    case true =>
      exact continued h write (advance h.prior current (by simp [token_is yes]) take) run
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
    obtain ⟨⟨_,a,_,_,u,_⟩,inspect,run⟩ := returned run
    have last : Flow tree s a u 0 := check text scope.opens start _ _ inspect
    have finish : q.tree = a ∧ q.stack = u := by
      obtain ⟨group,_,run⟩ := returned run
      cases group
      · cases Result.ok_injective run; exact ⟨rfl,rfl⟩
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨rfl,rfl⟩
    rintro ys stack ⟨valid,k,owed,bound⟩
    have cleared := owed.zero h.live id
    have mid := (put write _ valid).1
    change Valid t (xs.items.val :: keys ys) at mid
    have disjoint := (mid.guarded.2.2 scope (List.mem_of_getElem? (Blocks.read_body read))).2
    have target : scope.opens.val ≠ xs.items.val ∧ scope.opens.val ∉ keys ys :=
      ⟨fun eq => disjoint (List.mem_cons.mpr (.inl eq)),
        fun mem => disjoint (List.mem_cons_of_mem _ mem)⟩
    obtain ⟨work,same⟩ := copy xs.items scope.opens 0#usize _ _ _ _ _ _ _ transfer
      (keys ys) mid.tail target.2 target.1
    change s = p.stack at same
    rw [same] at last
    obtain ⟨zs,after,cost⟩ := last ys stack
    rw [finish.2,finish.1]
    have written : Balance p.tree (.Body (.More xs) :: ys) t (.Body (.More xs) :: ys) 256 :=
      pay (put write _) le_rfl
    obtain ⟨checked,spent⟩ := work mid.tail
    obtain ⟨final,used⟩ := cost checked
    refine ⟨zs,after,final,0,.clear,?_⟩
    have before := (written valid).2
    have := h.mono
    have allowed := terminal (l := xs) (a := t) (b := tree) (xs := ys) spent
    omega

end RustM4.ParserRoom.Meter
