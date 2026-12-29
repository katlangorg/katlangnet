import Relations.M4.ContextCost
import Relations.M4.DataEntry
import Relations.M4.DataRoot
import Proofs.M4.ParentGraph

/-! On a data entry the context allowance covers the exact charge
formula. Unreachable declarations can still consume source size. The
argument uses every child position, including repeated destinations. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural ParentGraph
open scoped Classical

variable {g : graph.Graph} {d : Network} {root : Part} {keep : graph.Instance → Bool}

private theorem child_seen {f : Frame} (prior : Seen g keep root f)
    (simpleHere : simple f.part) (read : Children g true f.part (d.children f.part))
    {q} (edge : q ∈ destinations d f.part) : ∃ c, Seen g keep root c ∧ c.part = q := by
  obtain ⟨p,path,label⟩ := f
  change simple p at simpleHere
  change Children g true p (d.children p) at read
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp edge
  obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨lt,atK⟩ := List.getElem?_eq_some_iff.mp get
  have move {ns title} (step : Below g keep ⟨p,path,label⟩ (below path ns title (d.children p))) :
      ∃ c, Seen g keep root c ∧ c.part = e.part := by
    have inside : k < (below path ns title (d.children p)).length := by simpa [below] using lt
    refine ⟨_,.under prior step (List.getElem_mem inside),?_⟩
    simp only [below,List.getElem_mapIdx]
    exact congrArg (fun a : Arc => a.part) atK
  cases p with
  | Expr => exact move (.expr read)
  | Rows => exact move (.rows read)
  | Body | Level | Head | Patterns => cases simpleHere

theorem data_seen (data : DataRoot g root) (table : Admit.Walk.Table g d)
    (here : root ∈ d.nodes) (keep : graph.Instance → Bool) {q} (reach : Reached d root q) :
    ∃ c, Seen g keep root c ∧ c.part = q := by
  have next : q ∈ d.nodes ∧ ∃ c, Seen g keep root c ∧ c.part = q := by
    induction reach with
    | here => exact ⟨here,_,.root,rfl⟩
    | next hit edge ih =>
      obtain ⟨inside,c,prior,rfl⟩ := ih
      obtain ⟨e,mem,rfl⟩ := List.mem_map.mp edge
      exact ⟨table.closed _ inside e mem, child_seen prior (data _ table here _ hit)
        (table.read _ inside) (List.mem_map.mpr ⟨e,mem,rfl⟩)⟩
  exact next.2

private theorem once {seen xs ys} (tour : Tour d seen xs ys) (one : seen.Nodup) :
    ys.Nodup := by
  induction tour with
  | halt => exact one
  | skip _ _ ih => exact ih one
  | enter fresh _ ih =>
    apply ih
    rw [List.nodup_append]
    exact ⟨one,by simp,by simp; rintro _ h rfl; exact fresh h⟩

private theorem count_keys (g : graph.Graph) (d : Network) (n h : Nat)
    {xs : List Part} {ks : List ContextKey} (one : xs.Nodup)
    (visible : ∀ p ∈ xs, ∃ tail, (p,tail) ∈ ks) :
    xs.length + 2 * (xs.flatMap (destinations d)).length ≤
        (ks.map (visitWork g d n h)).sum ∧
      3 * xs.length ≤ (ks.map (visitStorage g)).sum := by
  induction xs generalizing ks with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨new,unique⟩ := List.nodup_cons.mp one
    obtain ⟨tail,mem⟩ := visible _ List.mem_cons_self
    obtain ⟨before,after,rfl⟩ := List.append_of_mem mem
    have remaining : ∀ q ∈ rest, ∃ x, (q,x) ∈ before ++ after := by
      intro q hit
      obtain ⟨x,prior⟩ := visible q (.tail _ hit)
      rcases List.mem_append.mp prior with left|right
      · exact ⟨x,List.mem_append_left _ left⟩
      rcases List.mem_cons.mp right with eq|right
      · have same : q = p := congrArg Prod.fst eq
        exact (new (same ▸ hit)).elim
      exact ⟨x,List.mem_append_right _ right⟩
    obtain ⟨work,space⟩ := ih unique remaining
    have base := Nat.mul_le_mul_left (d.children p).length (Nat.le_add_right 2 (n*h))
    simp only [List.flatMap_cons,destinations,List.map_append,List.map_cons,List.sum_append,
      List.sum_cons,List.length_append,List.length_cons,List.length_map,visitWork,visitStorage]
      at work space ⊢
    constructor <;> omega

theorem data_allowance (data : DataRoot g root) (fits : FitsContexts g root) :
    FitsGraph g root := by
  obtain ⟨nodes,links,d,xs,keep,names,keys,places,height,steps,
    table,here,tour,covered,work,space⟩ := fits
  have visible : ∀ p ∈ xs, ∃ tail, (p,tail) ∈ keys := by
    intro p mem
    obtain ⟨f,seen,rfl⟩ := data_seen data table here keep ((tour.exact p).mp mem)
    obtain ⟨_,tail,_,held⟩ := covered.frames _ seen
    exact ⟨tail,held⟩
  obtain ⟨cost,size⟩ := count_keys g d names.length height (once tour .nil) visible
  refine ⟨d,xs,table,here,tour,nodes,links,?_,?_⟩
  · omega
  have := List.countP_le_length (p := fun q => decide (Multiple d root q)) (l := xs)
  omega

end RustM4.HostRules
