import TimeTravelZF.TripAgreementTrackSlot

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace Track
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Inputs.Archive.Links.Cert.Vault.Special
open Inputs.Archive.Links.Cert.Vault.Special.Support (clock)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check (header)
open Inputs.Archive.Links.Cert.Vault.Special.Support.Check.Origin
open Funding (required)
variable {log book vault shelf labels key : Term n}

open Exit Reindex
variable {ctx xs ann refs pc arg : Term n}

variable {driver : Program 4} {gate : Program 1}

def fromPending (ok : Proof Δ (pending N p s log ctx xs ann refs i f x t r w m g y q)) :
    Proof Δ (caller N p s log f x t r w m g y q) :=
  .conjRight (.conjRight (.conjRight (.conjRight ok)))

def pastOther (b c d : Term n) (ne : Proof Δ (Formula.eq a (neg g)).neg)
    (ok : Proof Δ (pending N p s log ctx xs ann refs (pos ctx (neg g)) f x t r w m g y q)) :
    Proof Δ (pending N p s log (push a ctx) (push b xs) (push c ann) (push d refs)
      (pos (push a ctx) (neg g)) f x t r w m g y q) := by
  have e := posMiss ctx ne
  have H := pushPending a b c d ok
  have A := Proof.conjRight H
  have B := Proof.conjRight A
  have C := Proof.conjRight B
  exact .conjIntro ((mapTwo Lists.lookup (.refl _) e).eqTrans (.conjLeft H))
    (.conjIntro ((mapTwo Lists.lookup (.refl _) e).eqTrans (.conjLeft A))
    (.conjIntro ((mapTwo Lists.lookup (.refl _) e).eqTrans (.conjLeft B))
    (.conjIntro ((mapTwo Lists.lookup (.refl _) e).eqTrans (.conjLeft C)) (.conjRight C))))

def chosen (ok : Proof Δ (pending N p s log ctx xs ann refs (pos ctx (neg g)) f x t r w m g y q)) :
    Proof Δ (selected ctx xs (neg g) (Mixed.payload t)) :=
  (Proof.conjLeft (Proof.conjRight ok)).eqTrans
    (mapOne .succ (.conjLeft (read (Proof.conjLeft (fromPending ok))).acc.value))


def currentTicket (ok : Proof Δ (caller N p s log f x t r w m g y q)) :
    Proof Δ (Mixed.ticket N p s g x t) := by
  have D := read (Proof.conjLeft ok)
  have A := Proof.conjRight D.acc.value
  have L := Proof.conjRight (Proof.conjRight A)
  have res := Denials.unpack (Proof.conjLeft L)
  have e : Proof Δ (.eq (required f) (required g)) :=
    mapOne .succ (.conjRight (.conjLeft (.conjRight ok)))
  let P := nonzeroTerm (Annotation.left t)
  have recd := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight A))) (branchAssumption _)
  have saved := Denials.rowOf recd
  exact .conjIntro (.conjLeft D.acc.value) (.conjIntro (.conjLeft A)
    (.conjIntro (.impIntro (Denials.makeRecord
      ⟨saved.lookup,saved.here,replaceBound (.refl _) (PRA.under P e) saved.grade,
        saved.localBound,saved.globalBound⟩ (.conjLeft recd)))
      (.conjIntro (Denials.pack ⟨res.live,res.page,res.origin,res.full,
        replaceBound (.refl _) e res.creditBound⟩) (.conjRight L))))

def runClash (archive : Mixed.Saved Δ gate ((source driver).budget p) p s book log vault shelf)
    (old : Synced Δ driver p i h s (Reindex.child (clashAddr g ctx) pc y xs))
    (ok : Proof Δ (pending ((source driver).budget p) p s log ctx xs ann refs
      (pos ctx (neg (g))) f x t r w m (g) y q))
    (hit : Proof Δ (selected ctx xs g arg)) :
    Synced Δ driver p (.unary .succ i) (Mixed.traceFor h t) (Mixed.boardFor s t) (Mixed.nextFor t (arg)) :=
  archive.resumeClash old (.conjLeft (.conjRight ok)) hit
    (currentTicket (fromPending ok)) (.conjLeft (useCaller (fromPending ok)))

def runSplit (archive : Mixed.Saved Δ gate ((source driver).budget p) p s book log vault shelf)
    (old : Synced Δ driver p i h s (Reindex.child (TreeScan.terminal g a ctx) pc y xs))
    (ok : Proof Δ (pending ((source driver).budget p) p s log ctx xs ann refs
      (pos ctx (neg (joinF g a))) f x t r w m (joinF g a) y q)) :
    Synced Δ driver p (.unary .succ i) (Mixed.traceFor h t) (Mixed.boardFor s t) (Mixed.nextFor t (Vault.pairArg ctx xs g a)) :=
  archive.resumeSplit old (.conjLeft (.conjRight ok))
    (currentTicket (fromPending ok)) (.conjLeft (useCaller (fromPending ok)))

def runInstanceAt (archive : Mixed.Saved Δ gate ((source driver).budget p) p s book log vault shelf)
    (old : Synced Δ driver p i h s (Reindex.child (unaryCell 7 (pair g b) ctx k) pc y xs))
    (ok : Proof Δ (pending ((source driver).budget p) p s log ctx xs ann refs
      (pos ctx (neg (tagTerm 10 g))) f x t r w m (tagTerm 10 g) y q)) :
    Synced Δ driver p (.unary .succ i) (Mixed.traceFor h t) (Mixed.boardFor s t) (Mixed.nextFor t (Vault.instArg y b ctx xs k)) :=
  archive.resumeInstanceAt old (.conjLeft (.conjRight ok))
    (currentTicket (fromPending ok)) (.conjLeft (useCaller (fromPending ok)))

def runInstanceN (archive : Mixed.Saved Δ gate ((source driver).budget p) p s book log vault shelf)
    (old : Synced Δ driver p i h s (Reindex.child (unaryCell 9 (pair g b) ctx k) pc y xs))
    (ok : Proof Δ (pending ((source driver).budget p) p s log ctx xs ann refs
      (pos ctx (neg (tagTerm 11 g))) f x t r w m (tagTerm 11 g) y q)) :
    Synced Δ driver p (.unary .succ i) (Mixed.traceFor h t) (Mixed.boardFor s t) (Mixed.nextFor t (Vault.numArg y b ctx xs k)) :=
  archive.resumeInstanceN old (.conjLeft (.conjRight ok))
    (currentTicket (fromPending ok)) (.conjLeft (useCaller (fromPending ok)))
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
