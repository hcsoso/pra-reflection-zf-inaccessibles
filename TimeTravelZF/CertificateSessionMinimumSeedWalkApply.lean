import TimeTravelZF.CertificateSessionMinimumSeedWalkRows
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan (tagTerm joinCode)
open Template (Row pairMove)
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SourceProgram.Checked (normalized combine)
variable {n : Nat} {Δ : List (Formula n)} {w g r s u v d a b c e x y : Term n}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200

def negativeRow (h : Inputs Δ w g r s u v d)
    (ha : Proof Δ (expression w a))
    (hb : Proof Δ (expression w b))
    (hx : Proof Δ (expression w x))
    (hy : Proof Δ (expression w y))
    (src : Row Δ w g (normalized 8 x a))
    (dst : Row Δ w g (normalized 8 y b))
    (l : Row Δ w g (linked r s u v d a b)) :
    Row Δ w g (linked r s u v d x y) := by
  let τ : Fin 9 → Term n :=
    (Fin.cases r (Fin.cases s (Fin.cases u (Fin.cases v (Fin.cases d (Fin.cases a (Fin.cases b (Fin.cases x (Fin.cases y Fin.elim0)))))))))
  have ok : ∀ i, Proof Δ (expression w (τ i)) :=
    (Fin.cases h.left (Fin.cases h.right (Fin.cases h.old (Fin.cases h.new (Fin.cases h.depth (Fin.cases ha (Fin.cases hb (Fin.cases hx (Fin.cases hy (fun k => Fin.elim0 k))))))))))
  have out := apply3 (τ := τ) h.ctx ok negativeLaw src dst l
  exact out

def binderRow (h : Inputs Δ w g r s u v d)
    (ha : Proof Δ (expression w a))
    (hb : Proof Δ (expression w b))
    (hx : Proof Δ (expression w x))
    (hy : Proof Δ (expression w y))
    (src : Row Δ w g (normalized 11 x a))
    (dst : Row Δ w g (normalized 11 y b))
    (l : Row Δ w g (linked r s u v (appCode .one (.numeral (program .succ)) (cons d .zero)) a b)) :
    Row Δ w g (linked r s u v d x y) := by
  let τ : Fin 9 → Term n :=
    (Fin.cases r (Fin.cases s (Fin.cases u (Fin.cases v (Fin.cases d (Fin.cases a (Fin.cases b (Fin.cases x (Fin.cases y Fin.elim0)))))))))
  have ok : ∀ i, Proof Δ (expression w (τ i)) :=
    (Fin.cases h.left (Fin.cases h.right (Fin.cases h.old (Fin.cases h.new (Fin.cases h.depth (Fin.cases ha (Fin.cases hb (Fin.cases hx (Fin.cases hy (fun k => Fin.elim0 k))))))))))
  have out := apply3 (τ := τ) h.ctx ok binderLaw src dst l
  exact out

def bothRow (h : Inputs Δ w g r s u v d)
    (ha : Proof Δ (expression w a))
    (hb : Proof Δ (expression w b))
    (hc : Proof Δ (expression w c))
    (he : Proof Δ (expression w e))
    (hx : Proof Δ (expression w x))
    (hy : Proof Δ (expression w y))
    (src : Row Δ w g (normalized 9 x (combine (program .pairCode) a c)))
    (dst : Row Δ w g (normalized 9 y (combine (program .pairCode) b e)))
    (l : Row Δ w g (linked r s u v d a b))
    (p : Row Δ w g (linked r s u v d c e)) :
    Row Δ w g (linked r s u v d x y) := by
  let τ : Fin 11 → Term n :=
    (Fin.cases r (Fin.cases s (Fin.cases u (Fin.cases v (Fin.cases d (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases e (Fin.cases x (Fin.cases y Fin.elim0)))))))))))
  have ok : ∀ i, Proof Δ (expression w (τ i)) :=
    (Fin.cases h.left (Fin.cases h.right (Fin.cases h.old (Fin.cases h.new (Fin.cases h.depth (Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases he (Fin.cases hx (Fin.cases hy (fun k => Fin.elim0 k))))))))))))
  have out := apply4 (τ := τ) h.ctx ok bothLaw src dst l p
  exact out

def sameRow (h : Inputs Δ w g r s u v d)
    (ha : Proof Δ (expression w a))
    (hb : Proof Δ (expression w b))
    (hc : Proof Δ (expression w c))
    (he : Proof Δ (expression w e))
    (hx : Proof Δ (expression w x))
    (hy : Proof Δ (expression w y))
    (src : Row Δ w g (normalized 6 x (combine (program .pairCode) a c)))
    (dst : Row Δ w g (normalized 6 y (combine (program .pairCode) b e)))
    (l : Row Δ w g (TermLink.linked d u v a b))
    (p : Row Δ w g (TermLink.linked d u v c e)) :
    Row Δ w g (linked r s u v d x y) := by
  let τ : Fin 11 → Term n :=
    (Fin.cases r (Fin.cases s (Fin.cases u (Fin.cases v (Fin.cases d (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases e (Fin.cases x (Fin.cases y Fin.elim0)))))))))))
  have ok : ∀ i, Proof Δ (expression w (τ i)) :=
    (Fin.cases h.left (Fin.cases h.right (Fin.cases h.old (Fin.cases h.new (Fin.cases h.depth (Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases he (Fin.cases hx (Fin.cases hy (fun k => Fin.elim0 k))))))))))))
  have out := apply4 (τ := τ) h.ctx ok (pairLaw 6 (.inl rfl)) src dst l p
  exact out

def lessRow (h : Inputs Δ w g r s u v d)
    (ha : Proof Δ (expression w a))
    (hb : Proof Δ (expression w b))
    (hc : Proof Δ (expression w c))
    (he : Proof Δ (expression w e))
    (hx : Proof Δ (expression w x))
    (hy : Proof Δ (expression w y))
    (src : Row Δ w g (normalized 7 x (combine (program .pairCode) a c)))
    (dst : Row Δ w g (normalized 7 y (combine (program .pairCode) b e)))
    (l : Row Δ w g (TermLink.linked d u v a b))
    (p : Row Δ w g (TermLink.linked d u v c e)) :
    Row Δ w g (linked r s u v d x y) := by
  let τ : Fin 11 → Term n :=
    (Fin.cases r (Fin.cases s (Fin.cases u (Fin.cases v (Fin.cases d (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases e (Fin.cases x (Fin.cases y Fin.elim0)))))))))))
  have ok : ∀ i, Proof Δ (expression w (τ i)) :=
    (Fin.cases h.left (Fin.cases h.right (Fin.cases h.old (Fin.cases h.new (Fin.cases h.depth (Fin.cases ha (Fin.cases hb (Fin.cases hc (Fin.cases he (Fin.cases hx (Fin.cases hy (fun k => Fin.elim0 k))))))))))))
  have out := apply4 (τ := τ) h.ctx ok (pairLaw 7 (.inr rfl)) src dst l p
  exact out

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FormLink
