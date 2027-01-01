import Proofs.M4.SourceSheetMovesIndex

/-! The holder supplied by source discovery is unique. In particular
a child of a call or spread cannot be the output of either body. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

variable {o : Opening} {s : Settled o} {d : Cast}

open Ownership Configured.SourceSettling

theorem child_at {key} (tame : Tame b key n) (mem : j ∈ kids b n) :
    ∃ e cs tag, b.nodes.val[n.val]? = some e ∧ Ownership.children b e.term = some cs ∧
      (j,tag) ∈ cs ∧ tag ≠ .inr .Fallback := by
  cases tame with
  | leaf read flat => simp [flat_kids read flat] at mem
  | @call _ _ f r _ read form _ row _ =>
    rw [kids_call read form row] at mem
    obtain ⟨v,at_,rfl⟩ := row
    have cs : Ownership.children b (.Call f r) = some (tagged .Callee f :: arguments v.val) := by
      simp [Ownership.children,at_]
    rcases List.mem_cons.mp mem with rfl|hit
    · exact ⟨_,_,_,read,form.symm ▸ cs,List.mem_cons_self,by nofun⟩
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp hit
    exact ⟨_,_,.inl i,read,form.symm ▸ cs,List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨(j,i),List.mk_mem_zipIdx_iff_getElem?.mpr get,rfl⟩),by nofun⟩
  | spread read form _ =>
    simp only [kids,read,Option.map_some,form,List.mem_singleton] at mem
    subst j
    exact ⟨_,_,_,read,by rw [form]; rfl,List.mem_cons_self,by nofun⟩

structure Parents (o : Opening) (nodes : graph.Node → Prop)
    (up : graph.Node → Option SourceImage.Discovery.Job) : Prop where
  top : nodes o.row ∧ up o.row = some (.body 0#usize)
  inner : ∀ d, o.c = some d → nodes d.item ∧ up d.item = some (.body d.prop.body)
  step : ∀ n, nodes n → Tame o.l.program (Cast.key o.c 0#usize) n →
    ∀ j ∈ kids o.l.program n, nodes j ∧ up j = some (.row n)

structure Placing (s : Settled o) : Prop where
  first : Placed s.u o.row
  body : ∀ d, o.c = some d → Placed s.u d.item
  child : ∀ n, Placed s.u n → ∀ j ∈ kids o.l.program n, Placed s.u j

theorem parents (s : Settled o) : Placing s ∧ ∃ nodes up, Parents o nodes up := by
  have state : Configured.Schedule.Settled o.l o.s s.u s.f s.layers s.a :=
    ⟨o.input,⟨none,o.start.run⟩,s.settle⟩
  obtain ⟨bs,ns,_,up,_,sole,built,_⟩ := settled_built state
  rw [o.start.fields.table] at sole built
  have output : ∀ id x n, id ∈ s.u.order.val →
      Single o.l.program id x n ∧ Loose o.l.program x →
      Placed s.u n ∧ ns n ∧ up n = some (.body id) := by
    intro id x n hit single
    obtain ⟨l,ok⟩ := level s hit single
    have row : (⟨n,id,.Output 0#usize⟩ : scope.Row) ∈ l.written.val :=
      by rw [ok.written]; exact List.mem_singleton_self _
    obtain ⟨a,get,one⟩ := sole.body id (built.owned id l ok.get (List.ne_nil_of_mem row)).1
    cases Option.some.inj (get.symm.trans ok.one.read)
    obtain ⟨v,at_,_,all⟩ := one.output
    have eq := same_row ok.one.out (ys := v.val) ⟨v,at_,rfl⟩
    exact ⟨built.rows l (List.mem_of_getElem? ok.get) _ row,all n (by rw [←eq]; simp)⟩
  have root := output _ _ _ (by rw [s.order.1]; exact List.mem_cons_self) (top o)
  have body := fun d (eq : o.c = some d) =>
    output _ _ _ (by simp [s.order.1,eq]) (inner eq)
  refine ⟨⟨root.1,fun d eq => (body d eq).1,?_⟩,ns,up,
    root.2,fun d eq => (body d eq).2,?_⟩
  · intro n here j mem
    obtain ⟨l,hit,occ⟩ := here
    obtain ⟨_,_,_,get,cs,in_,_⟩ := child_at (s.order.2.2.2.2.nodes l hit n occ) mem
    exact built.parts _ _ _ ⟨_,hit,occ⟩ get cs _ in_
  intro n live tame j mem
  obtain ⟨e,cs,read,order,_,each,_⟩ := sole.node _ live
  obtain ⟨_,_,_,get,edges,hit,ne⟩ := child_at tame mem
  cases Option.some.inj (get.symm.trans read)
  cases Option.some.inj (edges.symm.trans order)
  exact (each _ hit).2 ne

end RustM4.Sheet.SourceSheetMoves
