import Proofs.M4.SourceRootOwners
import Proofs.M4.SourcePhysicalSites

/-! A direct holder is a physical property of a particular node.
Redirecting a member can add a holder only at the new root's own
output. A completed cache entry cannot own any remaining site.
The unit closed by a completion cannot own a site below it either. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

def DirectSites (g : graph.Graph) (tasks : List Step) :=
  ∀ x ∈ tasks, ∀ key, (directive x).form = .Static key → OnlyHolder g (directive x)

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {price : Nat} {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {x : Step} {i : graph.Instance} {m : graph.Member} {p q : graph.Node}

theorem holder_before_mark {unit} (edit : Marked g h i unit)
    (held : Holds h q m) : Holds g q m := by
  obtain ⟨a,bodies,hit,rfl,set⟩ := edit
  obtain ⟨v,b,ps,opens,rows,mem,body,kind,no,empty,pars,nil,uses,free,read,one⟩ := held
  change bodies.val[v.body.val]? = some b at body
  rw [set] at body
  by_cases same : i.val = v.body.val
  · rw [←same,List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose] at body
    cases Option.some.inj body
    rw [same] at hit
    cases unit <;> exact ⟨v,a,ps,opens,rows,mem,hit,kind,no,empty,pars,nil,uses,free,read,one⟩
  rw [List.getElem?_set_ne same] at body
  exact ⟨v,b,ps,opens,rows,mem,body,kind,no,empty,pars,nil,uses,free,read,one⟩

private theorem redirected (edit : Replacement g h p (some m) i)
    (held : Holds h q m) : Gives g i q := by
  obtain ⟨v,entries,hit,rfl,set⟩ := edit
  obtain ⟨u,a,_,_,rows,member,body,kind,_,_,_,_,_,_,read,one⟩ := held
  change entries.val[m.val]? = some u at member
  rw [set,List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose] at member
  cases Option.some.inj member
  exact ⟨a,rows,body,kind,read,by rw [one]; exact List.mem_singleton_self _⟩

theorem DirectSites.tail (old : DirectSites g (x :: todo)) : DirectSites g todo :=
  fun _ hit => old _ (List.mem_cons_of_mem _ hit)

theorem DirectSites.flags {ps} (old : DirectSites g tasks) (edits : SourceImage.Flags g ps h) :
    DirectSites h tasks := by
  induction edits with
  | none => exact old
  | next edit _ ih =>
    exact ih fun y hit key fixed m held => old y hit key fixed m (holder_before_mark edit held)

theorem DirectSites.splice {u s w} (old : DirectSites g (x :: todo))
    (roots : RootSites l g units (x :: todo)) (member : u ∈ units)
    (entry : Recorded l.state u s) (root : s.root = some i)
    (apart : ∀ y ∈ todo, ownerOf y ≠ u) (reads : SiteReads g (directive x))
    (lit : Literal g (pendingNode x) w)
    (edit : Replacement g h (pendingNode x) (directive x).holder i) :
    DirectSites h todo := by
  intro y hit key form m held
  rcases (source_splice_reads reads.holder lit edit).2.2 _ m held with prior | ⟨same,_⟩
  · exact old.tail y hit key form m prior
  rw [same] at edit
  exact False.elim (apart y hit (roots.owner member entry root
    (List.mem_cons_of_mem _ hit) (redirected edit held)))

end RustM4.SourceAdmission.SourceBranches
