# Universalitas v0.6 — Weil, NS3D y puente
JMMB · QCAL ∞³. Referencias f0=141.7001 Hz, Ψ objetivo=0.999999.

## Enunciado conservado y alcance
La propuesta integra fórmula explícita de Weil, absorción no lineal universal y equivalencia RH–NS3D sobre la geometría alabeada g=dv²+e^(-v)(du²+Φ²dz²). Se conserva como programa de investigación, no como resolución certificada.
Para g de prueba C_c^∞(R), Fourier con signo positivo, la fórmula clásica suma sobre TODOS los ceros no triviales con multiplicidad:
sum_rho hat g((rho-1/2)/i) = hat g(i/2)+hat g(-i/2)-g(0)log π + (1/2π) integral hat g(t) Re Γ'/Γ(1/4+it/2) dt - sum_{n>=2} Λ(n)/sqrt(n) [g(log n)+g(-log n)].
El peso exp(-log(n)/2)=1/sqrt(n) es exacto. La realización geométrica de los términos Gamma y primos no se deduce de él. El toro y su gluing requieren definición global; v→-v no es isometría de la métrica original.

## NS3D
Con E=||ω||²/2, el balance clásico es E'=P-D, D=ν||∇ω||². Para un modelo absorbido E'+D≤P-A y A≥P-D implican E'≤0. Debe derivarse A del sistema clásico sin añadir disipación artificial. La escala u→a u da P→a³P y D→a²D; para P>0 no existe dominación instantánea universal por D. El control integral del exceso positivo es suficiente para continuación clásica bajo las hipótesis habituales, no demostrado aquí para todos los datos. En variedad curva la viscosidad de Hodge es una elección de modelo; Δ_H≥0 requiere signo -νΔ_H.
## Puente
Con z=Reρ-1/2 y Φ>0, (Φz)²≤0 implica z=0. Junto con el balance absorbido y su cota se obtiene simultáneamente confinamiento y no crecimiento. No implica equivalencia entre ambos dominios: las dos premisas son independientes. La estructura IdentidadCompletaWeil del usuario presupone la identidad; la estructura RegularidadUniversalNS3D presupone la cota. Se preservan sus consecuencias en el módulo con nombres condicionales.
## Estado
Seis teoremas candidatos Lean, sin marcadores de prueba incompleta; compilación pendiente. No prueba RH ni regularidad universal. Pendientes: representación aritmética positiva independiente, absorción clásica o control integral, correspondencia concreta, auditoría Lean, integración principal y manuscrito.
