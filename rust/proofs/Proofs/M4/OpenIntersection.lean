import Relations.M4.OpenIndex
import Proofs.M4.SearchOffers

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» RustM2

structure OpenTables (g : graph.Graph) (s : scope.Scopes) (f : Facts) (n : graph.Name) : Prop
    extends OpenIndex g s f n where
  provided : Aligned f.offers.provided
  answers : Aligned f.offers.answers

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts} {n : graph.Name}
variable {i : graph.Instance} {a : Summary} {v : alloc.vec.Vec graph.Instance}
variable {look : graph.Instance → Option graph.Member}

private theorem described (reads : ∀ k, Shown g s f k n (look k)) (ps : List Provider) :
    Offers g s f n ps ((ps.map Provider.key).filterMap look) := by
  induction ps with
  | nil => exact .none
  | cons p ps ih =>
    have here := reads p.key
    cases hit : look p.key with
    | none =>
      rw [hit] at here
      simpa [hit] using Offers.silent (v := p) here ih
    | some m =>
      rw [hit] at here
      simpa [hit] using Offers.shown (v := p) here ih

def selectKey (ks : List graph.Instance) (k : graph.Instance) : Option graph.Instance :=
  if k ∈ ks then some k else none

private theorem restrict (xs ys : List graph.Instance)
    (covers : ∀ k ∈ xs, ∀ m, look k = some m → k ∈ ys) :
    (xs.filter fun k => decide (k ∈ ys)).filterMap look = xs.filterMap look := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have rest := ih fun k mem => covers _ (List.mem_cons_of_mem _ mem)
    by_cases inside : x ∈ ys
    · cases h : look x <;> simp [inside,rest,h]
    have miss : look x = none := by
      cases h : look x with
      | none => rfl
      | some m => exact (inside (covers _ (by simp) m h)).elim
    simp [inside,miss,rest]

private theorem intersection (xs ys : List graph.Instance) (d : xs.Nodup) (e : ys.Nodup)
    (covers : ∀ k ∈ xs, ∀ m, look k = some m → k ∈ ys) :
    ((ys.map (selectKey xs)).filterMap fun o => o.bind look).Perm (xs.filterMap look) := by
  have swap : (ys.filter fun k => decide (k ∈ xs)).Perm
      (xs.filter fun k => decide (k ∈ ys)) := by
    refine (List.perm_ext_iff_of_nodup (e.sublist List.filter_sublist)
      (d.sublist List.filter_sublist)).mpr ?_
    intro k
    simp [and_comm]
  have equal : ((ys.map (selectKey xs)).filterMap fun o => o.bind look) =
      (ys.filter fun k => decide (k ∈ xs)).filterMap look := by
    clear swap e covers d
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      by_cases h : y ∈ xs
      · cases q : look y <;> simp [selectKey,h,q] at ih ⊢ <;> exact ih
      · simp [selectKey,h] at ih ⊢
        exact ih
  rw [equal,←restrict xs ys covers]
  exact swap.filterMap look

/-- Each physical index supplies one candidate or a skipped entry. A
shorter declaration list changes the order but preserves multiplicity. -/
structure Scan (f : Facts) (i : graph.Instance) (n : graph.Name) (stop : Usize)
    (xs : List (Option graph.Instance)) : Prop where
  width : opens.Facts.breadth f i n = .ok stop
  size : stop.val = xs.length
  bound : stop.val + 1 ≤ scanBound f n
  get : ∀ j : Usize, j.val < stop.val → ∀ o, xs[j.val]? = some o →
    opens.Facts.candidate f i n j = .ok o

theorem candidates (provided : Aligned f.offers.provided)
    (read : f.summaries.val[i.val]? = some a) (ok : Intersection g s f i n a v)
    (reads : ∀ k, Shown g s f k n (look k)) :
    ∃ stop xs ms, Scan f i n stop xs ∧ Offers g s f n a.providers.val ms ∧
      (xs.filterMap fun o => o.bind look).Perm ms := by
  have direct := described reads a.providers.val
  let ds := alloc.vec.Vec.deref v
  have decl : opens.Offers.impl.declaring f.offers n = .ok ds := by
    simp [opens.Offers.impl.declaring,fetch,ok.read,ds]
  have bound : scanBound f n = 1 + v.val.length := by simp [scanBound,ok.read]
  by_cases small : Slice.len ds < alloc.vec.Vec.len a.providers
  · refine ⟨Slice.len ds,v.val.map (selectKey (keys a)),_,⟨?_,?_,?_,?_⟩,direct,
      intersection _ _ ok.unique ok.distinct (fun k mem m h => ok.includes k mem m (h ▸ reads k))⟩
    · simp only [opens.Facts.breadth,summary read,bind_ok,decl,small,↓reduceIte]
    · simp [ds]
    · simp [bound,ds,Nat.add_comm]
    intro j lt o hit
    simp only [List.getElem?_map] at hit
    cases atJ : v.val[j.val]? with
    | none => simp [atJ] at hit
    | some k =>
      simp only [atJ,Option.map_some,Option.some.injEq] at hit
      obtain ⟨ans,get,owns⟩ := indexed provided i k
      have inside := (owns ()).trans (ok.opened k)
      rw [←hit,opens.Facts.candidate,summary read,bind_ok,decl,bind_ok]
      simp only [small,↓reduceIte,fetch,ds,deref_val,atJ,bind_ok,get]
      cases ans <;> simp [selectKey,←inside,core.option.Option.is_some]
  · refine ⟨alloc.vec.Vec.len a.providers,(keys a).map some,_,⟨?_,?_,?_,?_⟩,direct,?_⟩
    · simp only [opens.Facts.breadth,summary read,bind_ok,decl,small,↓reduceIte]
    · simp [keys]
    · simp [UScalar.lt_equiv,ds] at small
      simp [bound]
      omega
    · intro j lt o hit
      simp only [keys,List.getElem?_map] at hit
      cases atJ : a.providers.val[j.val]? with
      | none => simp [atJ] at hit
      | some k =>
        simp only [atJ,Option.map_some,Option.some.injEq] at hit
        rw [←hit,opens.Facts.candidate,summary read,bind_ok,decl,bind_ok]
        simp only [small,↓reduceIte,fetch,deref_val,atJ,bind_ok]
    · simp [keys,List.filterMap_map,Function.comp_def]

end RustM4.Lookup
