import SylvesterOrderBase
import SylvesterBatch01
namespace Sylvester
set_option maxRecDepth 12000
theorem order01 : certified 14168 17834 batch01 := by
  constructor <;> decide +kernel
theorem len01 : batch01.length = 512 := by decide +kernel
end Sylvester
