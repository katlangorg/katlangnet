import Proofs.M4.AcquiredQueue
import Proofs.M4.FamilySites
import Proofs.M4.Coherent

/-! No caller-supplied stack, cache, parser history or admission result.
For a returned analysis, the scan and its input graph come from the
actual acquisition. The fixed reports and the completion flags still
decide whether the enclosing program reaches admission. -/

namespace RustM4.Loading

open Aeneas.Std katlang_kernel RustM3 RustM3.Projection

private theorem published_frame {a b} (pub : publish a = .ok b) :
    b.root = a.root ∧ b.modules.enabled = a.modules.enabled := by
  obtain ⟨flag,read,iff⟩ := Route.decision a
  cases flag
  · rw [publish,read,bind_ok,ite_eq_right Bool.false_ne_true] at pub
    cases Result.ok_injective pub
    exact ⟨rfl,rfl⟩
  cases root : a.root with
  | none =>
    rw [publish,read,bind_ok,ite_eq_left rfl,root] at pub
    cases Result.ok_injective pub
    exact ⟨rfl,rfl⟩
  | some id =>
    obtain ⟨_,_,_,_,rfl,_⟩ := Route.on_root pub (iff.mp rfl) root
    exact ⟨root,rfl⟩

private theorem offered {l : Loaded} {a b : Analysis} {flag}
    (pass : passes l = .ok b) (pub : publish b = .ok a)
    (start : l.root = a.document.root) (prior : NoImports l.modules flag) :
    Offer a flag := by
  obtain ⟨_,provisional,modules,_,_,fresh⟩ := Route.retains pass
  obtain ⟨_,same,missing,published,checked,_⟩ := Route.submitted pub fresh
  obtain ⟨root,enabled⟩ := published_frame pub
  have definite : a.provisional = false := same.trans (provisional.trans prior.2.2)
  have link : Eligible a ↔ Clear a := by simp [Eligible,Clear,definite]
  refine ⟨⟨preserves pub (by rw [modules]; exact prior.1),
    by rw [enabled,modules]; exact prior.2.1,by rw [missing,modules]; exact prior.2.2⟩,
    definite,published.trans link,?_⟩
  refine checked.trans ?_
  unfold Admissible
  rw [link]
  refine and_congr_right fun clear => ?_
  have ready : Eligible b := by
    obtain ⟨flag',read,iff⟩ := Route.decision b
    apply iff.mp
    cases flag'
    · rw [publish,read,bind_ok,ite_eq_right Bool.false_ne_true] at pub
      cases Result.ok_injective pub
      exact iff.mpr (link.mpr clear)
    rfl
  rw [root,(Applied.join pass ready).root,start]

theorem pending_offer {t cap profile ops policy table a}
    (run : with_modules t cap profile ops policy (some table) = .ok a) :
    RootRefusal t cap (some table) a ∨
    (¬ Over t (some table) ∧ Spec Grammar.language t cap profile a.document ∧
    ∃ init g p v prop flag n m g' n' loader arena l,
      parser.parse t cap profile = .ok a.document ∧
      acquire t a.document profile ops policy (some table) = .ok l ∧
      graph.Graph.empty = .ok init ∧
      lower.append 0#usize t a.document init = .ok (Lowering.baseOf 0#usize init,g) ∧
      prelude.install g ops = .ok (p,v) ∧
      graph.Graph.property v p.directive = .ok prop ∧
      diagnostics.Notices.blocked a.document.diagnostics = .ok flag ∧
      reports.Reports.new a.document.diagnostics = .ok n ∧
      modules.acquire.load v a.document.root p
        ⟨Slice.len t,prop.name,flag,a.document.diagnostics.capacity,profile⟩ (some table) n =
          .ok (m,g',n') ∧
      m = l.modules ∧ n' = l.initial ∧
      modules.acquire.Loader.new v
        ⟨Slice.len t,prop.name,flag,a.document.diagnostics.capacity,profile⟩ table =
          .ok (loader,arena) ∧
      (a.document.root = none ∧
          Offer a flag ∨
        ∃ id xs, a.document.root = some id ∧
          modules.discover.sites arena loader.directive ⟨id,false,1#usize⟩ = .ok xs ∧
          (Deferred xs.val = true → Offer a flag) ∧
          (OnlyInClauses arena id loader.directive → Offer a flag) ∧
          (∀ b, Families arena id b → Offer a flag))) := by
  by_cases over : Over t (some table)
  · exact .inl (Route.refused_root run over)
  refine .inr ⟨over,?_⟩
  obtain ⟨d,get,spec⟩ := source_parser t cap profile
  have parse := (Route.entry run over).1
  cases Result.ok_injective (get.symm.trans parse)
  rw [Route.normal over,parse,bind_ok] at run
  obtain ⟨l,loaded,run⟩ := returned run
  unfold katlang_kernel.complete at run
  obtain ⟨_,pass,pub⟩ := returned run
  obtain ⟨root,init,g,p,v,prop,flag,n,m,g',n',loader,arena,new,append,install,read,
    blocked,reports,load,modules,initial,first,visits⟩ := acquired_queue loaded
  have grant := offered (flag := flag) pass pub root
  refine ⟨spec,init,g,p,v,prop,flag,n,m,g',n',loader,arena,l,parse,loaded,new,append,
    install,read,blocked,reports,load,modules,initial,first,?_⟩
  rcases visits with ⟨why,idle⟩|⟨id,xs,atRoot,scan,queued⟩
  · exact .inl ⟨why,grant idle⟩
  exact .inr ⟨id,xs,atRoot,scan,fun marked => grant (queued marked),
    fun rule => grant (queued (deferred_sites rule scan)),
    fun _ shape => grant (queued (deferred_sites (shape.only _) scan))⟩

end RustM4.Loading
