import TimeTravelZF.TripAgreementTrackExecute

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

open Exit Reindex Lowering Placement Funding Annotation
namespace Batch
variable {ctx xs ann refs ms tag : Term n}

def condition (N p s log y q tag x t r m f w g : Term n) :=
  Formula.imp (.eq tag (.numeral 8)) (.imp (.eq (Annotation.left t) .zero)
    (caller N p s log f x t r w m g y q))

def pattern : Formula 14 := condition (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13)

set_option maxHeartbeats 2000000 in
theorem freePattern : QuantifierFree pattern := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

def terms (N p s log y q tag x t r m f w g : Term n) : Fin 14 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases y (Fin.cases q (Fin.cases tag (Fin.cases x (Fin.cases t (Fin.cases r (Fin.cases m (Fin.cases f (Fin.cases w (Fin.cases g (Fin.elim0))))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem instantiate (N p s log y q tag x t r m f w g : Term n) :
    pattern.subst (terms N p s log y q tag x t r m f w g) = condition N p s log y q tag x t r m f w g := by
  simp only [pattern,terms,condition,caller,holds,Mixed.ticket,Mixed.useAt,Mixed.payload,
    Travel.denial,Env.frozen,Mixed.frameFor,dest,Exit.branch,nonzeroTerm,Formula.neg,
    Denials.record,Denials.live,Denials.held,Travel.slot,tableAt,compiledTable,part,tailAt,
    entries,drop,cat,Internal.lower,required,cost,Funding.reserve,plus,depth,demand,summary,width,dots,
    same,graph,stamp,credit,history,snoc,pointsTo,Links.number,sourceF,Links.context,notes,children,site,
    fixedPart,Links.record,Links.target,Ledger.entry,Annotation.page,Annotation.deps,Annotation.frame,
    Annotation.left,Annotation.pivot,counter,origin,keyData,markData,keyDot,markDot,compatible,
    Links.shape,Denials.rank,ObjectWalk.Mixed.ready,ObjectWalk.Mixed.onNote,ObjectWalk.Mixed.exactRows,
    Rows.pending,Rows.positions,Rows.selects,aligned,Inputs.passes,bad,bundle,Env.obj,Env.nums,
    Vault.Correspondence.agreement,Library.Partial.Walk.code,ObjectWalk.Joint.valid,
    ObjectWalk.Joint.inScope,ObjectWalk.Joint.probe,ObjectWalk.Joint.edges,ObjectWalk.Joint.dots2,
    ObjectWalk.Joint.mask,mapped,ObjectWalk.compare,ObjectWalk.check,ObjectWalk.world,ObjectWalk.addr,
    size,push,fst,snd,pair,Formula.subst,Term.subst_ternary,Term.subst_unary,Term.subst_binary,
    Term.subst_zero,Term.subst_one,Term.numeral,Term.subst,Fin.cases_zero]
  rfl

def repack {t' r' m' : Term n} (et : Proof Δ (.eq t t')) (er : Proof Δ (.eq r r'))
    (em : Proof Δ (.eq m m')) (ok : Proof Δ (condition N p s log y q tag x t r m f w g)) :
    Proof Δ (condition N p s log y q tag x t' r' m' f w g) := by
  rw [← instantiate] at ok ⊢
  refine Annotation.transport freePattern ?_ ok
  exact consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq et (consEq er (consEq em (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (fun i => Fin.elim0 i))))))))))))))

def transfer {f' w' g' : Term n} (ef : Proof Δ (.eq f f')) (ew : Proof Δ (.eq w w'))
    (eg : Proof Δ (.eq g g')) (ok : Proof Δ (condition N p s log y q tag x t r m f w g)) :
    Proof Δ (condition N p s log y q tag x t r m f' w' g') := by
  rw [← instantiate] at ok ⊢
  refine Annotation.transport freePattern ?_ ok
  exact consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq ef (consEq ew (consEq eg (fun i => Fin.elim0 i))))))))))))))
end Batch
end Track

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
