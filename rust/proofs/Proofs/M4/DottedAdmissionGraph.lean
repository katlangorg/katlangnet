import Proofs.M4.DottedAdmissionRecord
import Proofs.M4.Letters

/-! The submitted ordinals are in bounds. Count distinct requested
spellings, since a name request need not allocate a new handle. -/

namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)

variable {z : Size} {block : Bool} {s : host.Submission} {e : host.Entry}

def familyChart (z : Size) (block : Bool) (s : host.Submission) :=
  Chart z (Dotted.requests z.count z.depth z.uses block) (ready z block) s

private def numbered (c : Char) (n : Nat) :=
  (List.range n).map (fun i => c :: Nat.toDigits 10 i)

private def names (z : Size) :=
  ["M".toList,"Z".toList,"Q".toList,"Inside".toList] ++
    (numbered 'X' z.count ++ (numbered 'A' z.count ++ numbered 'H' z.uses))

private theorem different (c : Char) (n : Nat) : (numbered c n).Nodup := by
  apply List.nodup_range.map
  intro i j eq
  have same := (List.cons.inj eq).2
  simpa using congrArg (fun ds => Nat.ofDigitChars 10 ds 0) same

private theorem names_unique (z : Size) : (names z).Nodup := by
  refine List.nodup_append.mpr ⟨by decide,List.nodup_append.mpr ⟨different _ _,
    List.nodup_append.mpr ⟨different _ _,different _ _,?_⟩,?_⟩,?_⟩
  · simp [numbered]
  · simp [numbered,or_imp,forall_and]
  change ∀ x ∈ [['M'],['Z'],['Q'],['I','n','s','i','d','e']], ∀ y ∈ _, x ≠ y
  simp [numbered,or_imp,forall_and]

private theorem printed (c : Char) (i : Nat) :
    String.ofList (c :: Nat.toDigits 10 i) = String.ofList [c] ++ toString i := by
  apply String.toList_inj.mp
  change _ = (String.ofList [c] ++ i.repr).toList
  rw [String.toList_append,String.toList_ofList,String.toList_ofList,Nat.toList_repr]
  rfl

private theorem requested (z : Size) (b : Bool) (x) (mem : x ∈ names z) :
    Write.word (String.ofList x) ∈ Dotted.requests z.count z.depth z.uses b := by
  unfold Dotted.requests
  dsimp only
  simp only [List.mem_append]
  rcases List.mem_append.mp mem with fixed|more
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at fixed
    rcases fixed with rfl|rfl|rfl|rfl <;> simp
  rcases List.mem_append.mp more with xnames|rest
  · obtain ⟨i,h,rfl⟩ := List.mem_map.mp xnames
    exact .inl (.inl (.inl (.inl (.inl (.inr (List.mem_flatMap.mpr ⟨i,h,by
      rw [printed]
      exact List.mem_cons_self⟩))))))
  rcases List.mem_append.mp rest with anames|hnames
  · obtain ⟨i,h,rfl⟩ := List.mem_map.mp anames
    exact .inl (.inl (.inl (.inl (.inl (.inr (List.mem_flatMap.mpr ⟨i,h,by
      rw [printed]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))⟩))))))
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp hnames
  rw [printed]
  exact .inl (.inl (.inr (List.mem_map.mpr ⟨i,h,rfl⟩)))

private def encode (xs : List Char) : Words.Word :=
  .text (RustM2.Encoding.units (String.ofList xs))

theorem enough (h : familyChart z block s) : z.words ≤ s.arena.names.words.val.length := by
  have inj : Function.Injective encode := by
    intro x y heq
    have := RustM2.Encoding.units_injective (Words.Word.text.inj heq)
    simpa using congrArg String.toList this
  have sub : (names z).map encode ⊆ s.arena.names.words.val.map Words.label := by
    intro w mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    obtain ⟨k,get⟩ := h.names _ (requested z block x hx)
    apply List.mem_of_getElem? (i := k.val)
    rw [List.getElem?_map]
    exact get
  have le := ((names_unique z).map inj).length_le_of_subset sub
  simp only [List.length_map,names,numbered,List.length_append,List.length_cons,
    List.length_nil,List.length_range] at le
  unfold Size.words
  omega

theorem alias_lt {i t} (h : AliasAt z i t) : t < z.terms := by
  unfold Size.terms
  rcases h with ⟨_,rfl⟩|⟨k,lt,_,rfl⟩ <;> omega

theorem familyChart.valid (h : familyChart z block s) (start : entry z.count z.depth block e) :
    Host.WellFormed s e s.arena s.access := by
  have words := enough h
  have nodes : s.arena.nodes.val.length = z.terms + (if block then 1 else 0) := h.nodes
  have bodies : s.arena.bodies.val.length = z.top + 1 := h.bodies
  have rows : s.arena.rows.val.length = 2 := by
    simpa only [List.length_map,List.length_cons,List.length_nil] using
      congrArg List.length (show s.arena.rows.val.map (·.val) = [[],[0#usize]] from h.rows)
  refine ⟨Chart.valid h,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases e <;> simp only [entry,Host.Bounds.Starts] at start ⊢
    · rw [bodies,start.2]
      exact Nat.lt_succ_self _
    rw [nodes,start.1,start.2]
    exact Nat.lt_succ_self _
  · intro x mem
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨pos,site⟩ := h.terms i x get
    refine ⟨?_,by rw [site]; trivial⟩
    unfold Size.words at words
    unfold Size.terms at nodes
    generalize x.term = t at pos ⊢
    cases pos <;> simp only [Host.Bounds.Term,Option.not_mem_none,IsEmpty.forall_iff,
      implies_true,and_true] <;> omega
  · intro r mem i hi
    have key := List.mem_map_of_mem (f := fun a => a.val) mem
    rw [h.rows] at key
    change r.val ∈ [[],[0#usize]] at key
    simp at key
    rcases key with zero|one
    · rw [zero] at hi
      cases hi
    rw [one] at hi
    obtain rfl := List.mem_singleton.mp hi
    change 0 < _
    unfold Size.terms at nodes
    omega
  · simp [h.links]
  · simp [h.patterns]
  · intro b mem
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
    have shape := h.scopes i b get
    refine ⟨by rw [shape.opens,rows]; decide,by rw [rows]; have := shape.out; omega,
      by simp [shape.args,h.patterns],by simp [shape.parent],?_,by simp [shape.arms]⟩
    rcases shape.kind with written|⟨n,kind,pos⟩
    · rw [written]; trivial
    rw [kind]
    have := alias_lt pos
    change n.val < _
    omega
  · intro p mem
    obtain ⟨_,lt,_,bound,site,_⟩ := h.table p mem
    exact ⟨lt_of_lt_of_le lt words,by omega,by rw [site]; trivial⟩
  intro x mem
  rw [RustM2.deref_val] at mem
  rw [h.access x mem]
  trivial

theorem Size.links_eq (z : Size) :
    z.linkCount = (((z.count + (if z.depth = 0 then 0 else 1) : Nat) + 2*z.levels : Nat) +
      (2 + z.uses) : Nat) := rfl

theorem familyChart.size (h : familyChart z block s) :
    nodeUnits s.arena ≤ 33554432 ∧ linkUnits s.arena ≤ 134217728 := by
  have rows : s.arena.rows.val.map (fun v => v.val.length) = [0,1] := by
    change s.arena.rows.val.map (List.length ∘ fun v : alloc.vec.Vec graph.Node => v.val) = _
    rw [←List.map_map,h.rows]
    rfl
  have c := z.limits
  unfold nodeUnits linkUnits
  simp only [h.nodes,h.bodies,h.members,h.patterns,h.links,rows,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,RustM2.new_val,
    ready,Size.terms,Size.top,Size.links_eq]
  split <;> split <;> omega

end RustM4.HostRules.DottedAdmission
