import Proofs.M4.SourceLoadHit

/-! The data still needed when the loader pops a task. A rejected
visit needs neither a source address nor an import region. A cache
hit requires the address but does not parse a new document. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

def requestAt (l : Loader) (c : Context) (x : modules.discover.Load) (t : Target) : Request :=
  ⟨t,x,c,Loading.origin l c x⟩

def NewRegions (l : Loader) (g : graph.Graph) (r : Request) (item : SourceImage.Resource) :=
  r.context.depth.val < l.limits.depth.val →
    l.state.requests.val.length < l.limits.count.val →
      ∀ room, Loading.nested l.profile r (some room) →
        ∀ text, item.response = .Source text →
          ∀ v : Requests, v.val = l.state.requests.val ++ [r.target.url] →
            BeforeTag (sent l v) g r room text

theorem NewRegions.children {l g r item} (fresh : NewRegions l g r item) :
    ChildrenOf l g r item := by
  intro depth count room nest text source v log
  exact (fresh depth count room nest text source v log).regions

def AtHead (o : Origin) (l : Loader) (g : graph.Graph) : Step → Prop
  | .Visit c x =>
    x.branch = none → ∀ t word item, Selected l g o.table x t word item →
      let r := requestAt l c x t
      SiteReads g x ∧ SpliceAt o l g r ∧
        (l.cached.val[t.index.val]? = some none → NewRegions l g r item)
  | .Complete r u _ => ∃ s id, InProgress o l g r u s id

/-- Keep the production witnesses needed to extend the queue facts.
The rank and the actual step call are proved alongside the effect. -/
inductive Effect (o : Origin) (l : Loader) (g : graph.Graph) (n : reports.Reports)
    (units : List graph.Unit) (todo : List Step) :
    Step → Loader → graph.Graph → reports.Reports → List graph.Unit → List Step → Prop where
  | refused {c x out} : Effect o l g n units todo (.Visit c x) (missing l) g out units todo
  | deferred {c x w k h out} : x.branch = some w →
      Loader.visit l g n o.table c x = .ok (k,h,out) →
      Effect o l g n units todo (.Visit c x) k h out units todo
  | fresh {c x t word item k h out ids tasks} :
      Selected l g o.table x t word item → l.cached.val[t.index.val]? = some none →
      Fetch l g n (requestAt l c x t) item units todo k h out ids tasks →
      Effect o l g n units todo (.Visit c x) k h out ids tasks
  | cached {c x t word item u s id k h out} :
      Selected l g o.table x t word item → l.cached.val[t.index.val]? = some (some u) →
      Recorded l.state u s → s.root = some id →
      Reuse l g n (requestAt l c x t) u s id k h out →
      Effect o l g n units todo (.Visit c x) k h out units todo
  | closed {r u prior s id b k h} : InProgress o l g r u s id →
      Receipt (cleared l r) b r u false →
      Replacement g h r.literal.node r.literal.holder id →
      Publication b r u s n.errors prior k →
      Effect o l g n units todo (.Complete r u prior) k h n units todo

def Taken (price : Nat) (o : Origin) (l : Loader) (g : graph.Graph) (n : reports.Reports)
    (units : List graph.Unit) (x : Step) (todo : List Step) :=
  ∃ k h out ids tasks, Loader.step l g n o.table x = .ok (k,h,out) ∧
    Effect o l g n units todo x k h out ids tasks ∧ Walking price o k h ids tasks ∧
    Stack k.work tasks ∧ rank k tasks < rank l (x :: todo)

variable {price : Nat} {o : Origin} {l : Loader} {g : graph.Graph}
  {units : List graph.Unit} {todo : List Step} {step : Step}

theorem Walking.take (p : Walking price o l g units (step :: todo))
    (fit : CallerTables.Fits o.ops (some o.table))
    (rate : Rate price) (cost : ScanRate price) (head : AtHead o l g step)
    (stack : Stack l.work todo) (n : reports.Reports) : Taken price o l g n units step todo := by
  cases step with
  | Complete r u prior =>
    obtain ⟨s,id,frame⟩ := head
    obtain ⟨k,h,b,run,charge,edit,save,next,work,less⟩ := p.finish fit stack frame n
    exact ⟨k,h,n,units,todo,by rw [Loader.step,run,bind_ok]; rfl,.closed frame charge edit save,
      next,work,less⟩
  | Visit c x =>
    cases tag : x.branch with
    | some w =>
      obtain ⟨k,h,out,run,next,work,less⟩ := p.deferred tag stack n
      exact ⟨k,h,out,units,todo,run,.deferred tag run,next,work,less⟩
    | none =>
      have slots := p.loaded.state.aligned
      have route : Dispatch l g n o.table c x :=
        dispatch p.loaded.targets slots.1 slots.2.1 p.loaded.joining tag
      cases route with
      | refusal call =>
        exact ⟨_,_,_,units,todo,call,.refused,p.refused.1,stack,p.refused.2⟩
      | @fresh t word item sel empty call =>
        let r := requestAt l c x t
        obtain ⟨reads,_,before⟩ := head tag t word item sel
        have ranges := (before empty).children
        obtain ⟨k,h,out,ids,tasks,run,change,next,work,less,added,_⟩ :=
          p.loaded.state.fresh (r := r) stack sel.idle empty sel.chosen sel.atIndex
            (reads.origin (r := r)) (p.loaded.booked.limits p.loaded.state.files).1
            rate cost ranges n
        exact ⟨k,h,out,ids,tasks,call.trans run,.fresh sel empty change,
          p.fetch (r := r) rate cost ranges change next added,work,less⟩
      | @reuse t word item u sel hit call =>
        obtain ⟨reads,site,_⟩ := head tag t word item sel
        obtain ⟨k,h,out,s,id,run,entry,root,paid,_,next,work,less⟩ :=
          p.hit (r := requestAt l c x t) stack reads site sel hit n
        exact ⟨k,h,out,units,todo,call.trans run,.cached sel hit entry root paid,next,work,less⟩

end RustM4.SourceAdmission.SourceBranches
