import TimeTravelZF.LinkVaultNested

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
variable {driver : Program 4} {key frame deps : Term n}

def pairArg (ctx xs f h : Term n) :=
  evidencePair (Exit.get ctx xs f) (Exit.get ctx xs h)

def resumeSplit (state : Proof Δ (onTape N p i g s (child (TreeScan.terminal f h ctx) pc w xs)))
    (sel : Proof Δ (selected ctx xs (neg (joinF f h)) (denial y t frame deps)))
    (ret : Return Δ N s y t j a d u v y) :
    Proof Δ (onTape N p (.unary .succ i) (push (Travel.move y t y t j) g)
      (result s a d u v j t) (Exit.next (tableAt p) frame deps (pairArg ctx xs f h) j)) := by
  let L := clashCell f (deniedCtx f ctx)
  let R := clashCell h (deniedCtx h ctx)
  have e := Exit.project (Δ := Δ) (.numeral 2) 4 (pair f h) ctx L R pc w xs
  have ok := Proof.conjLeft (Proof.conjRight state)
  have out := Exit.splitStep (tableAt p) ok e sel ret
  exact Reindex.progress state (q := 4) (by decide)
    (liveControl (.numeral 2) 4 (pair f h) ctx L R pc w xs) e.tag out

def readySplit (old : Funding.Ready Δ driver p i g s (TreeScan.terminal f h ctx) pc w xs)
    (src : Proof Δ (Denials.chosen ((source driver).budget p) p s ctx xs
      y t j a d u v key (joinF f h) l frame deps)) :
    Funding.Ready Δ driver p (.unary .succ i) (push (Travel.move y t y t j) g)
      (result s a d u v j t) l (.unary .succ key) (Exit.branch key frame)
      (shifted (pairArg ctx xs f h) j deps) := by
  have q := Proof.conjRight src
  have use := Proof.conjRight q
  have back := resumeSplit (pc := pc) (w := w) old.site.sync.state (.conjLeft q)
    (Denials.useLive (.conjRight use))
  exact (Denials.rowOf (.conjLeft use)).resume (old.site.sync.forward back)

def returnsTo (s t : Term n) :=
  result s (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) (origin t) (markDot t)

def tripMoves (g t : Term n) :=
  push (Travel.move (keyDot t) (markDot t) (keyDot t) (markDot t) (origin t)) g

def State.receive (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (hit : Proof Δ (pointsTo log (size log) f t r))
    (ready : Funding.Ready Δ driver p (.unary .succ i) (tripMoves g t) (returnsTo s t)
      (Annotation.left t) (.unary .succ (counter t)) (Exit.branch (counter t) (Annotation.frame t))
      (push arg (Annotation.deps t)))
    (head : Proof Δ (Cert.valid (world ((source driver).budget p) p (returnsTo s t))
      (scope log) (sourceF r) arg c)) :
    State Δ driver p (.unary .succ i) (tripMoves g t) (returnsTo s t)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t)) (push arg (Annotation.deps t))
      (push (note c) (notes r)) book log (push (pointer c) (children r))
      (push c (Env.get vault (number r))) vault := by
  have run := old.live.state.run
  have info := History.fetch run.history hit
  have frozen := Ledger.get run.state.pages (Proof.conjLeft info)
  have data := Cert.read head
  have rows := Inputs.extend (Archive.recover (keyData t) (markData t) (Annotation.pivot t)
    (origin t) (markDot t) frozen) (Proof.conjLeft data)
  have links := Inputs.extend (Proof.conjRight info) (Proof.conjLeft (Proof.conjRight data))
  exact ⟨⟨⟨⟨⟨⟨ready,rows⟩,Ledger.trip _ _ _ _ _ _ run.state.pages⟩,run.history,links⟩,
    old.live.state.sites,Sites.fetch old.live.state.sites hit⟩,
    addHead (fetch old.saved hit) head⟩,trip _ _ _ _ _ _ old.saved⟩
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
