import Proofs.M4.SourceClauseArrivalCompute

/-! A target follows the keyword or a consumed comma. The quoted case
advances immediately. Otherwise the expression receives the loan. The
original normalization proof pays for all 256 possible dot copies. -/

namespace RustM4.Configured.SourceClauseArrival.Gauge

open Aeneas.Std katlang_kernel RustM3 parser Access.Root ParserRoom
open Journal (OnTape Tracked stamp Clean)
open Meter (Valid Ranked Edge clock key keys load width Pays Spent monotone still)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations
open Meter (token_is text_edge emit single copied_targets)

theorem started {b} (run : opens.Parser.starts_target p b = .ok true) : Hot p.input := by
  rw [opens.Parser.starts_target] at run
  obtain ⟨t,current,run⟩ := returned run
  obtain ⟨yes,start,run⟩ := returned run
  cases yes
  · cases Result.ok_injective run
  refine ⟨t,current,?_,?_⟩ <;> cases k : t.kind <;>
    simp [k,layout.starts,layout.closer] at *

theorem target {l} (h : Start w p q) (run : opens.Parser.open_target p l = .ok q) :
    Issued p (.Body (.Target l)) q := by
  rintro xs stack units ⟨valid,ready,k,owed,bound⟩
  have quiet := ready.rest
  have hot : Hot p.input := by
    rcases ready with idle | ⟨_,_,_,_,yes⟩
    · exact (idle l List.mem_cons_self).elim
    exact yes
  rw [opens.Parser.open_target.eq_def] at run
  obtain ⟨m,first,run⟩ := returned run
  rw [Parser.body] at first
  obtain ⟨s,push,first⟩ := returned first
  cases Result.ok_injective first
  have next := Targets.pushed stack push
  have clear : Quiet (.Body (.More l) :: xs) := by
    intro v mem
    rcases List.mem_cons.mp mem with eq | old
    · cases eq
    exact quiet v old
  have cap : (total p.tree (.Body (.More l) :: xs) + 32 + 2 * units : Nat) ≤ 190 * clock p.input + 8 + 123 := by
    rw [owed.zero h.live id,billing _ _ _ l.items.val rfl] at bound
    rw [billing _ _ _ l.items.val rfl]
    simp only [fee] at bound ⊢
    omega
  obtain ⟨quoted,_,run⟩ := returned run
  cases quoted
  · rw [Parser.expression] at run
    obtain ⟨_,top,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨_,Targets.pushed next top,valid,.inl ?_,123,.due hot,?_⟩
    · intro v mem
      rcases List.mem_cons.mp mem with eq | old
      · cases eq
      exact clear v old
    rw [cons _ _ _ rfl]
    simpa only [added,fee,Nat.add_zero] using cap
  obtain ⟨⟨_,r⟩,taken,run⟩ := returned run
  obtain ⟨_,form,run⟩ := returned run
  obtain ⟨⟨_,_⟩,url,run⟩ := returned run
  obtain ⟨⟨args,_⟩,add,run⟩ := returned run
  obtain ⟨_,save,run⟩ := returned run
  obtain ⟨⟨id,b⟩,callee,run⟩ := returned run
  have bill := ((emit url (text_edge form)).trans (single add save)).trans
    (emit callee (fun _ => trivial))
  have last := node (p := {p with input := r, tree := b, stack := s}) (f := .Call id args) (fun _ => trivial) _ run
  obtain ⟨ys,after,work⟩ := ((spent bill _).trans last) _ next
  obtain ⟨final,safe,cost⟩ := work valid clear
  obtain ⟨_,read,live,_⟩ := hot
  have lt := Meter.advance h.prior read live taken
  have le : clock r ≤ clock q.input :=
    monotone (Journal.yield_node {p with input := r, tree := b, stack := s} _ _ _ _ run)
  change total q.tree ys ≤ total p.tree (.Body (.More l) :: xs) + 5 at cost
  exact ⟨ys,after,final,.inl safe,0,.clear,by simp only [added]; omega⟩

private theorem continued {l : opens.OpenList} (h : Start w p q)
    (write : raw.Tree.put p.tree l.items n = .ok a)
    (lt : clock p.input < clock r) (hot : Hot r)
    (call : Parser.body {p with input := r, tree := a} (.Target l) = .ok q) :
    Issued p (.Body (.More l)) q := by
  rw [Parser.body] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  rintro xs stack units ⟨valid,ready,k,owed,bound⟩
  obtain ⟨post,cost⟩ := Meter.put write _ valid
  refine ⟨_,Targets.pushed stack push,post,.inr ⟨_,xs,rfl,ready.rest,hot⟩,0,.clear,?_⟩
  rw [owed.zero h.live id] at bound
  change total a (.Body (.Target l) :: xs) + 2 * (units + 1) ≤ 190 * clock r + 8 + 0
  simp only [total,List.map_cons,List.sum_cons,fee,keys,List.flatMap_cons,key] at cost bound ⊢
  omega

private theorem terminal {l : opens.OpenList}
    (used : load b (keys xs) ≤ load a (keys xs) + 256 * (width a l.items.val - (0#usize).val)) :
    total b xs + 258 ≤ total a (.Body (.More l) :: xs) := by
  rw [billing _ _ _ l.items.val rfl]
  simp only [total,fee]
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
    obtain ⟨more,start,run⟩ := returned run
    cases more
    case true =>
      exact continued h write (Meter.advance h.prior current (by simp [token_is yes]) take) (started start) run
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
    rintro ys stack units ⟨valid,ready,k,owed,bound⟩
    have cleared := owed.zero h.live id
    have mid := (Meter.put write _ valid).1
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
    obtain ⟨checked,spent⟩ := work mid.tail
    obtain ⟨final,safe,used⟩ := cost checked ready.rest
    refine ⟨zs,after,final,.inl safe,0,.clear,?_⟩
    have before : total t (.Body (.More xs) :: ys) ≤ total p.tree (.Body (.More xs) :: ys) + 256 := by
      have := (Meter.put write _ valid).2
      unfold total
      omega
    have := h.mono
    have allowed := terminal (l := xs) (a := t) (b := tree) (xs := ys) spent
    simp only [added]
    omega

end RustM4.Configured.SourceClauseArrival.Gauge
